/-
Copyright (c) 2026 John Roehm. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Roehm

# Group commutators of unitaries near the identity, with explicit constants

Two estimates in a unital C⋆-algebra that control one step of the Solovay-Kitaev recursion.

* `norm_commutator_exp_sub_exp_le`: for skew-adjoint `X`, `Y` with `Z = X * Y - Y * X`,
  `‖e^X e^Y e^{-X} e^{-Y} - e^Z‖ ≤ (‖X‖ + ‖Y‖) * ‖Z‖`.
  The right-hand side carries the norm of `Z`, not the cube of the norms of `X` and `Y`. In the
  recursion `Z` is the logarithm of the residual, so the error of the step is linear in the constant
  of the balanced decomposition `Z = [X, Y]`.
* `norm_groupCommutator_sub_le`: for unitaries `V` within `ε` of `P` and `W` within `ε` of `Q`,
  `‖V W V⋆ W⋆ - P Q P⋆ Q⋆‖ ≤ 2 ε (‖P - 1‖ + ‖Q - 1‖ + ε)`.

Both use that multiplication by a unitary preserves the norm, so no power of the dimension enters.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib

set_option autoImplicit false

namespace SKEFTHawking.FKLW.UnitaryCommutatorBounds

open NormedSpace Set

variable {A : Type*} [CStarAlgebra A]

/-- The exponential of a skew-adjoint element is unitary. -/
theorem exp_mem_unitary {X : A} (hX : star X = -X) : exp X ∈ unitary A := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  exact exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hX)

theorem star_smul_skew {X : A} (hX : star X = -X) (t : ℝ) : star (t • X) = -(t • X) := by
  rw [star_smul, hX, smul_neg, star_trivial]

/-- Multiplying by exponentials of skew-adjoint elements on both sides preserves the norm. -/
theorem norm_exp_mul_mul_exp {X Y : A} (hX : star X = -X) (hY : star Y = -Y) (M : A) :
    ‖exp X * M * exp Y‖ = ‖M‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ (exp_mem_unitary hY),
    CStarRing.norm_mem_unitary_mul _ (exp_mem_unitary hX)]

/-- Derivative of `t ↦ e^{tX} M(t) e^{tY}`. -/
theorem hasDerivAt_exp_mul_mul_exp (X Y : A) {M : ℝ → A} {M' : A} {t : ℝ}
    (hM : HasDerivAt M M' t) :
    HasDerivAt (fun s : ℝ => exp (s • X) * M s * exp (s • Y))
      (exp (t • X) * (X * M t + M' + M t * Y) * exp (t • Y)) t := by
  have h := ((hasDerivAt_exp_smul_const X t).mul hM).mul (hasDerivAt_exp_smul_const' Y t)
  convert h using 1
  simp only [Pi.mul_apply]
  noncomm_ring

/-- First-order bound: conjugating by `e^{tX}` moves `M` by at most `t ‖[X, M]‖`. -/
theorem norm_conj_sub_le {X : A} (hX : star X = -X) (M : A) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • X) * M * exp (t • -X) - M‖ ≤ ‖X * M - M * X‖ * t := by
  have hd : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt (fun s : ℝ => exp (s • X) * M * exp (s • -X))
        (exp (s • X) * (X * M + 0 + M * -X) * exp (s • -X)) (Icc 0 t) s := fun s _ =>
    (hasDerivAt_exp_mul_mul_exp X (-X) (hasDerivAt_const s M)).hasDerivWithinAt
  have hb : ∀ s ∈ Ico (0 : ℝ) t,
      ‖exp (s • X) * (X * M + 0 + M * -X) * exp (s • -X)‖ ≤ ‖X * M - M * X‖ := fun s _ => by
    rw [norm_exp_mul_mul_exp (star_smul_skew hX s)
      (star_smul_skew (by rw [star_neg, hX]) s)]
    apply le_of_eq; congr 1; noncomm_ring
  simpa using norm_image_sub_le_of_norm_deriv_le_segment' hd hb t ⟨ht, le_rfl⟩

/-- A curve starting at `0` whose speed at `t` is at most `C t` ends within `C / 2`. -/
theorem norm_le_half_of_speed_le {f f' : ℝ → A} {C : ℝ} (h0 : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hb : ∀ t, 0 ≤ t → ‖f' t‖ ≤ C * t) :
    ‖f 1‖ ≤ C / 2 := by
  have hB : ∀ t : ℝ, HasDerivAt (fun s : ℝ => C * s ^ 2 / 2) (C * t) t := fun t => by
    have := (((hasDerivAt_id t).pow 2).const_mul C).div_const 2
    exact this.congr_deriv (by simp only [id]; push_cast; ring)
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (f := f) (f' := f') (B := fun s : ℝ => C * s ^ 2 / 2) (B' := fun t => C * t)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) (by simp [h0]) hB
    (fun t ht => hb t ht.1) (x := 1) ⟨zero_le_one, le_rfl⟩
  simpa using h

/-- Second-order bound: `e^X M e^{-X} = M + [X, M]` up to `½ ‖[X, [X, M]]‖`. -/
theorem norm_conj_sub_sub_le {X : A} (hX : star X = -X) (M : A) :
    ‖exp X * M * exp (-X) - M - (X * M - M * X)‖ ≤
      ‖X * (X * M - M * X) - (X * M - M * X) * X‖ / 2 := by
  set Z := X * M - M * X with hZ
  have hd : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ => exp (s • X) * M * exp (s • -X) - M - s • Z)
      (exp (t • X) * Z * exp (t • -X) - Z) t := fun t => by
    have h := ((hasDerivAt_exp_mul_mul_exp X (-X) (hasDerivAt_const t M)).sub_const M).sub
      ((hasDerivAt_id t).smul_const Z)
    refine h.congr_deriv ?_
    rw [one_smul]; congr 3; rw [hZ]; noncomm_ring
  have h := norm_le_half_of_speed_le (by simp) hd (fun t ht => norm_conj_sub_le hX Z ht)
  simpa using h

theorem exp_neg_mul_exp (X : A) : exp (-X) * exp X = 1 := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [← exp_add_of_commute (Commute.neg_left (Commute.refl X)), neg_add_cancel, exp_zero]

theorem exp_mul_exp_neg (X : A) : exp X * exp (-X) = 1 := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [← exp_add_of_commute (Commute.neg_right (Commute.refl X)), add_neg_cancel, exp_zero]

/-- Exponentials of skew-adjoint elements are no further apart than their exponents. -/
theorem norm_exp_sub_exp_le {X Y : A} (hX : star X = -X) (hY : star Y = -Y) :
    ‖exp X - exp Y‖ ≤ ‖X - Y‖ := by
  have hnY : star (-Y) = -(-Y) := by rw [star_neg, hY]
  have hd : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ => exp (s • X) * (1 : A) * exp (s • -Y))
        (exp (s • X) * (X * 1 + 0 + 1 * -Y) * exp (s • -Y)) (Icc 0 1) s := fun s _ =>
    (hasDerivAt_exp_mul_mul_exp X (-Y) (hasDerivAt_const s 1)).hasDerivWithinAt
  have hb : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖exp (s • X) * (X * 1 + 0 + 1 * -Y) * exp (s • -Y)‖ ≤ ‖X - Y‖ := fun s _ => by
    rw [norm_exp_mul_mul_exp (star_smul_skew hX s) (star_smul_skew hnY s)]
    apply le_of_eq; congr 1; noncomm_ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 ⟨zero_le_one, le_rfl⟩
  have h2 : ‖exp X * exp (-Y) - 1‖ ≤ ‖X - Y‖ := by simpa using h
  have hYY : exp (-Y) * exp Y = 1 := exp_neg_mul_exp Y
  calc ‖exp X - exp Y‖ = ‖(exp X * exp (-Y) - 1) * exp Y‖ := by
        rw [sub_mul, mul_assoc, hYY, mul_one, one_mul]
    _ = ‖exp X * exp (-Y) - 1‖ := CStarRing.norm_mul_mem_unitary _ (exp_mem_unitary hY)
    _ ≤ _ := h2

/-- Splitting bound: `‖e^{X+Y} - e^X e^Y‖ ≤ ½ ‖[X, Y]‖` for skew-adjoint `X`, `Y`. -/
theorem norm_exp_add_sub_mul_le {X Y : A} (hX : star X = -X) (hY : star Y = -Y) :
    ‖exp (X + Y) - exp X * exp Y‖ ≤ ‖X * Y - Y * X‖ / 2 := by
  have hnX : star (-X) = -(-X) := by rw [star_neg, hX]
  have hnY : star (-Y) = -(-Y) := by rw [star_neg, hY]
  have hS : star (X + Y) = -(X + Y) := by rw [star_add, hX, hY]; abel
  have hd : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ => exp (s • -X) * exp (s • (X + Y)) * exp (s • -Y) - 1)
      (exp (t • -X) * (-X * exp (t • (X + Y)) + (X + Y) * exp (t • (X + Y)) +
        exp (t • (X + Y)) * -Y) * exp (t • -Y)) t := fun t =>
    (hasDerivAt_exp_mul_mul_exp (-X) (-Y) (hasDerivAt_exp_smul_const' (X + Y) t)).sub_const 1
  have hb : ∀ t : ℝ, 0 ≤ t →
      ‖exp (t • -X) * (-X * exp (t • (X + Y)) + (X + Y) * exp (t • (X + Y)) +
        exp (t • (X + Y)) * -Y) * exp (t • -Y)‖ ≤ ‖X * Y - Y * X‖ * t := fun t ht => by
    rw [norm_exp_mul_mul_exp (star_smul_skew hnX t) (star_smul_skew hnY t)]
    have h1 := norm_conj_sub_le hS Y ht
    have h2 : (X + Y) * Y - Y * (X + Y) = X * Y - Y * X := by noncomm_ring
    rw [h2] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [← norm_neg, ← CStarRing.norm_mul_mem_unitary
      (exp (t • (X + Y)) * Y * exp (t • -(X + Y)) - Y) (exp_mem_unitary (star_smul_skew hS t))]
    congr 1
    have h3 : exp (t • -(X + Y)) * exp (t • (X + Y)) = 1 := by
      rw [smul_neg]; exact exp_neg_mul_exp _
    rw [sub_mul, mul_assoc _ (exp (t • -(X + Y))), h3, mul_one]
    noncomm_ring
  have h := norm_le_half_of_speed_le (by simp) hd hb
  simp only [one_smul] at h
  refine le_trans (le_of_eq ?_) h
  rw [← CStarRing.norm_mem_unitary_mul (exp (X + Y) - exp X * exp Y) (exp_mem_unitary hnX),
    ← CStarRing.norm_mul_mem_unitary _ (exp_mem_unitary hnY)]
  congr 1
  rw [mul_sub, sub_mul, ← mul_assoc (exp (-X)) (exp X), exp_neg_mul_exp, one_mul, exp_mul_exp_neg]

/-- **Group commutator of exponentials.** For skew-adjoint `X`, `Y` with commutator
`Z = X * Y - Y * X`, the group commutator of `e^X` and `e^Y` is within `(‖X‖ + ‖Y‖) ‖Z‖`
of `e^Z`. -/
theorem norm_commutator_exp_sub_exp_le {X Y : A} (hX : star X = -X) (hY : star Y = -Y) :
    ‖exp X * exp Y * exp (-X) * exp (-Y) - exp (X * Y - Y * X)‖ ≤
      (‖X‖ + ‖Y‖) * ‖X * Y - Y * X‖ := by
  set Z := X * Y - Y * X with hZdef
  have hnX : star (-X) = -(-X) := by rw [star_neg, hX]
  have hnY : star (-Y) = -(-Y) := by rw [star_neg, hY]
  have hZ : star Z = -Z := by
    rw [hZdef, star_sub, star_mul, star_mul, hX, hY]; noncomm_ring
  have hstar : star (exp X) = exp (-X) := by rw [← hX, ← star_exp]
  have hstar' : star (exp (-X)) = exp X := by rw [← hstar, star_star]
  have hconj : exp X * exp Y * exp (-X) = exp (exp X * Y * exp (-X)) := by
    let u : Aˣ := ⟨exp X, exp (-X), exp_mul_exp_neg X, exp_neg_mul_exp X⟩
    let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
    exact (exp_units_conj u Y).symm
  have hW : star (exp X * Y * exp (-X)) = -(exp X * Y * exp (-X)) := by
    rw [star_mul, star_mul, hstar, hstar', hY]; noncomm_ring
  have hZY : star (Z + Y) = -(Z + Y) := by rw [star_add, hZ, hY]; abel
  have h1 : ‖exp (exp X * Y * exp (-X)) - exp (Z + Y)‖ ≤ ‖X * Z - Z * X‖ / 2 := by
    refine (norm_exp_sub_exp_le hW hZY).trans (le_trans (le_of_eq ?_) (norm_conj_sub_sub_le hX Y))
    congr 1; rw [← hZdef]; abel
  have h2 := norm_exp_add_sub_mul_le hZ hY
  have h3 : ‖X * Z - Z * X‖ ≤ 2 * (‖X‖ * ‖Z‖) := by
    refine (norm_sub_le _ _).trans ?_
    nlinarith [norm_mul_le X Z, norm_mul_le Z X]
  have h4 : ‖Z * Y - Y * Z‖ ≤ 2 * (‖Y‖ * ‖Z‖) := by
    refine (norm_sub_le _ _).trans ?_
    nlinarith [norm_mul_le Y Z, norm_mul_le Z Y]
  have h5 : exp X * exp Y * exp (-X) * exp (-Y) - exp Z =
      ((exp (exp X * Y * exp (-X)) - exp (Z + Y)) + (exp (Z + Y) - exp Z * exp Y)) * exp (-Y) := by
    rw [hconj, sub_add_sub_cancel, sub_mul, mul_assoc (exp Z), exp_mul_exp_neg, mul_one]
  rw [h5, CStarRing.norm_mul_mem_unitary _ (exp_mem_unitary hnY)]
  refine (norm_add_le _ _).trans ?_
  nlinarith

/-- The exponential of a skew-adjoint element is within its norm of the identity. -/
theorem norm_exp_sub_one_le {X : A} (hX : star X = -X) : ‖exp X - 1‖ ≤ ‖X‖ := by
  simpa using norm_exp_sub_exp_le hX (Y := (0 : A)) (by simp)

/-- Replacing `P` by `V` in `P W P⋆` costs `2 ‖V - P‖ ‖W - 1‖`: only the part of `W` away
from the identity feels the change. -/
theorem norm_conj_sub_conj_le {V P : A} (hV : V ∈ unitary A) (hP : P ∈ unitary A) (W : A) :
    ‖V * W * star V - P * W * star P‖ ≤ 2 * ‖V - P‖ * ‖W - 1‖ := by
  have hVV : V * star V = 1 := Unitary.mul_star_self_of_mem hV
  have hPP : P * star P = 1 := Unitary.mul_star_self_of_mem hP
  have e : V * W * star V - P * W * star P =
      (V - P) * (W - 1) * star V + P * (W - 1) * star (V - P) := by
    rw [star_sub]
    have : V * W * star V - P * W * star P =
        V * (W - 1) * star V - P * (W - 1) * star P + (V * star V - P * star P) := by
      noncomm_ring
    rw [this, hVV, hPP, sub_self, add_zero]
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hV), mul_assoc P,
    CStarRing.norm_mem_unitary_mul _ hP]
  have h1 := norm_mul_le (V - P) (W - 1)
  have h2 := norm_mul_le (W - 1) (star (V - P))
  rw [norm_star] at h2
  nlinarith

/-- **Stability of the group commutator near the identity.** If `V`, `W` are unitaries within `ε`
of `P`, `Q`, the group commutators differ by at most `2 ε (‖P - 1‖ + ‖Q - 1‖ + ε)`. -/
theorem norm_groupCommutator_sub_le {V W P Q : A} (hV : V ∈ unitary A) (hW : W ∈ unitary A)
    (hP : P ∈ unitary A) (hQ : Q ∈ unitary A) {ε : ℝ} (h1 : ‖V - P‖ ≤ ε) (h2 : ‖W - Q‖ ≤ ε) :
    ‖V * W * star V * star W - P * Q * star P * star Q‖ ≤
      2 * ε * (‖P - 1‖ + ‖Q - 1‖ + ε) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans h1
  have hWW : W * star W = 1 := Unitary.mul_star_self_of_mem hW
  have hQQ : Q * star Q = 1 := Unitary.mul_star_self_of_mem hQ
  have a1 : ‖V * W * star V * star W - P * W * star P * star W‖ ≤ 2 * ε * (‖Q - 1‖ + ε) := by
    rw [← sub_mul, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hW)]
    refine (norm_conj_sub_conj_le hV hP W).trans ?_
    have : ‖W - 1‖ ≤ ‖Q - 1‖ + ε := by
      have := norm_add_le (W - Q) (Q - 1)
      rw [sub_add_sub_cancel] at this; linarith
    gcongr
  have a2 : ‖P * W * star P * star W - P * Q * star P * star Q‖ ≤ 2 * ε * ‖P - 1‖ := by
    have e : P * W * star P * star W - P * Q * star P * star Q =
        P * (W * star P * star W - Q * star P * star Q) := by noncomm_ring
    rw [e, CStarRing.norm_mem_unitary_mul _ hP]
    refine (norm_conj_sub_conj_le hW hQ (star P)).trans ?_
    have : ‖star P - 1‖ = ‖P - 1‖ := by rw [← norm_star, star_sub, star_star, star_one]
    rw [this]; gcongr
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (P * W * star P * star W) _
    _ ≤ _ := by linarith

end SKEFTHawking.FKLW.UnitaryCommutatorBounds
