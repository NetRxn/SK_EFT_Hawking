import SKEFTHawking.PolarContour
import SKEFTHawking.LatticeCharacterGrowth

/-!
# Coefficient asymptotics for weight `w ≤ 0`: the logarithmic correction `(w - 3/2) log S`

Let `J(τ) = q⁻¹ ∑ₖ b(k) qᵏ` converge on the upper half plane, with real `b(k)` and `b(0) = 1`, and
let `J(-1/τ) = τ^w J(τ)` with `w = -2j`, `j` a natural number. The coefficient of `qⁿ` in `J` is
`b(n + 1)`. With `S = 4π √n`,

`b(n + 1) = (-1)^j √(2π) (4π)^(1 - w) exp S S^(w - 3/2) (1 - (4 (1 - w)² - 1) / (8 S) + O(S⁻²))`.

The argument is that of `SKEFTHawking.PolarContour`, which is the case `w = 0`. The inversion
contributes `τ^(2j) = (i/√n)^(2j) (1 - iu)^(2j)` on the contour `τ = (u + i)/√n`. The constant part
gives the sign, the power `(4π/S)^(2j)` and with it the change of the exponent from `-3/2` to
`w - 3/2`. The factor `(1 - iu)^(2j)` changes the next coefficient only.

* `exists_weightedSaddle_sub_le`: the saddle integral with a factor `(1 - iu)^k`, for every `k`, by
  the recurrence that one integration by parts gives (the recurrence of the Bessel functions).
* `norm_div_im_pow_smul`: `|J(τ)| / (Im τ)^j` is invariant under `SL₂(ℤ)`. On the minor arc this
  gives the same bound as in weight zero, and it is where `w ≤ 0` is used.
* `exists_weighted_coefficient_expansion`, `tendsto_weighted_coefficient_div`,
  `tendsto_log_weighted_coefficient`: two terms of the expansion, the ratio, and the logarithm.
* `even_of_nonneg`: nonnegative coefficients force `4 ∣ w`.
* `exists_coloredPartition_expansion`, `tendsto_log_coloredPartition`: the instance `1/Δ`, of weight
  `-12`, whose coefficients are the numbers of partitions in 24 colours. The logarithmic term is
  `-(27/2) log S`.

The condition `4 ≤ n` says that the contour height `1/√n` is at most `1/2`.

## Scope

The rule is proved for one scalar function with integral powers of `q`, trivial multiplier, a pole
of order one at the cusp and even weight `w ≤ 0`. Odd weights are left out because there are no
examples: applying the inversion twice gives `J = -J`. No instance with odd `j` is proved here. The
hypotheses are satisfied by few functions. `J Δ` is then a modular form of level one and weight
`12 - 2j` with constant term 1, so `J` is the modular invariant plus a constant for `j = 0`, one of
`E₁₀/Δ`, `E₈/Δ`, `E₆/Δ`, `E₄/Δ` for `j = 1, 2, 3, 4`, or `1/Δ` for `j = 6`, and for `j = 5` and
`j ≥ 7` there is none. This remark is not proved here. The instance proved below is `j = 6`. For
`j = 0` the hypotheses are those of `PolarContour`, with instances in
`SKEFTHawking.CharacterAsymptotics`. The theorem is not a statement about arbitrary characters: for
a vector of characters, several polar terms or a multiplier the contributions have to be added, and
positive weight is not treated. The function `1/Δ` counts the oscillator states of 24 free bosons.
It is not a full partition function, which would contain the momenta or the integral over them, and
that changes the weight. So the exponent depends on the function that is counted, and nothing is
said here about the entropy of a black hole.

The results are classical (Rademacher and Zuckerman for forms of negative weight; the attribution is
from memory and not checked against the source), and no novelty is claimed.
-/

noncomputable section

namespace SKEFTHawking.WeightedContour

open Complex MeasureTheory Filter UpperHalfPlane PolarContour
open scoped Real Topology MatrixGroups

local notation "𝕢" => Function.Periodic.qParam

/-! ## The saddle integrals with a power -/

/-- The saddle integrand with the factor `(1 - iu)^k`. -/
def weightedIntegrand (k : ℕ) (S : ℝ) (z : ℂ) : ℂ :=
  (1 - z * I) ^ k * cexp (-(S / 2) * z ^ 2 / (1 - z * I))

/-- The integral over the major arc with the factor `(1 - iu)^k`, after removal of `exp S`. Up to
`O(exp (-S/4))` this is `2π exp(-S) I_{k+1}(S)`, with a modified Bessel function. -/
def weightedSaddle (k : ℕ) (S : ℝ) : ℂ := ∫ u in (-1 : ℝ)..1, weightedIntegrand k S u

/-- The coefficient of `-1/S` in the expansion of the saddle integral, `(4 (k + 1)² - 1) / 8`. -/
def saddleCoeff (k : ℕ) : ℝ := (4 * (k + 1) ^ 2 - 1) / 8

private theorem one_sub_ne_zero (u : ℝ) : (1 - u * I : ℂ) ≠ 0 := by
  obtain ⟨w, hw, -⟩ := inv_facts u
  exact right_ne_zero_of_mul_eq_one hw

private theorem continuous_weightedIntegrand (k : ℕ) (S : ℝ) :
    Continuous fun u : ℝ => weightedIntegrand k S u := by
  have h : Continuous fun u : ℝ => (1 - u * I : ℂ) ^ k := by fun_prop
  exact h.mul (continuous_saddle S)

private theorem weightedSaddle_zero (S : ℝ) : weightedSaddle 0 S = saddleIntegral S := by
  simp only [weightedSaddle, weightedIntegrand, saddleIntegral, pow_zero, one_mul]

private theorem hasDerivAt_weightedIntegrand (k : ℕ) (S u : ℝ) :
    HasDerivAt (fun u : ℝ => weightedIntegrand (k + 2) S u)
      (-I * ((k + 2) * weightedIntegrand (k + 1) S u +
        S / 2 * (weightedIntegrand (k + 2) S u - weightedIntegrand k S u))) u := by
  have hv := one_sub_ne_zero u
  have h1 : HasDerivAt (fun z : ℂ => 1 - z * I) (-I) (u : ℂ) := by
    simpa using ((hasDerivAt_id (u : ℂ)).mul_const I).const_sub 1
  have h2 : HasDerivAt (fun z : ℂ => -(S / 2 : ℂ) * z ^ 2) (-(S / 2) * (2 * u)) (u : ℂ) := by
    simpa using (hasDerivAt_pow 2 (u : ℂ)).const_mul (-(S / 2 : ℂ))
  have h3 := ((h1.pow (k + 2)).mul (h2.div h1 hv).cexp).comp_ofReal
  refine h3.congr_deriv ?_
  simp only [weightedIntegrand, Pi.pow_apply]
  have hu : (u : ℂ) = I * ((1 - u * I) - 1) := by linear_combination (u : ℂ) * I_sq
  generalize cexp (-(S / 2) * u ^ 2 / (1 - u * I)) = E
  generalize hw : (1 - u * I : ℂ) = v at *
  have hpow : v ^ (k + 2 - 1) = v ^ (k + 1) := rfl
  rw [hpow, hu]
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  ring

private theorem norm_boundary_le (k : ℕ) (S : ℝ) {u : ℝ} (hu : u ^ 2 = 1) :
    ‖weightedIntegrand k S u‖ ≤ 2 ^ k * rexp (-(S / 4)) := by
  have h1 : ‖(1 - u * I : ℂ)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have : |u| = 1 := by rw [← Real.sqrt_sq_eq_abs, hu, Real.sqrt_one]
    rw [norm_mul, norm_I, Complex.norm_real, Real.norm_eq_abs, this]
    norm_num
  have h2 : (-(S / 2) * u ^ 2 / (1 - u * I) : ℂ) = ((-(S / 4) : ℝ) : ℂ) * (1 + u * I) := by
    have hu' : (u : ℂ) ^ 2 = 1 := by exact_mod_cast hu
    rw [div_eq_iff (one_sub_ne_zero u), hu']
    push_cast
    linear_combination (-(S / 4 : ℂ)) * (u ^ 2 * I_sq - hu')
  rw [weightedIntegrand, norm_mul, norm_pow, h2, Complex.norm_exp]
  have h3 : (((-(S / 4) : ℝ) : ℂ) * (1 + u * I)).re = -(S / 4) := by simp
  rw [h3]
  gcongr

/-- **The recurrence of the saddle integrals**, by one integration by parts, up to the boundary
terms. -/
private theorem weightedSaddle_add_two (k : ℕ) {S : ℝ} (hS : 0 < S) :
    ‖weightedSaddle (k + 2) S - weightedSaddle k S +
      (2 * (k + 2) / S : ℝ) * weightedSaddle (k + 1) S‖ ≤ 2 ^ (k + 4) / S * rexp (-(S / 4)) := by
  have i0 := (continuous_weightedIntegrand k S).intervalIntegrable (μ := volume) (-1) 1
  have i1 := (continuous_weightedIntegrand (k + 1) S).intervalIntegrable (μ := volume) (-1) 1
  have i2 := (continuous_weightedIntegrand (k + 2) S).intervalIntegrable (μ := volume) (-1) 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
    (fun u _ => hasDerivAt_weightedIntegrand k S u)
    (((i1.const_mul _).add ((i2.sub i0).const_mul _)).const_mul _)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (i1.const_mul _)
    ((i2.sub i0).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i2 i0] at h
  have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have e : weightedSaddle (k + 2) S - weightedSaddle k S +
      (2 * (k + 2) / S : ℝ) * weightedSaddle (k + 1) S =
        ((2 / S : ℝ) : ℂ) * I * (weightedIntegrand (k + 2) S (1 : ℝ) -
          weightedIntegrand (k + 2) S (-1 : ℝ)) := by
    rw [← h]
    simp only [weightedSaddle]
    push_cast
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  have b1 := norm_boundary_le (k + 2) S (u := 1) (by norm_num)
  have b2 := norm_boundary_le (k + 2) S (u := -1) (by norm_num)
  rw [e, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  calc 2 / S * _ ≤ 2 / S * (2 ^ (k + 2) * rexp (-(S / 4)) + 2 ^ (k + 2) * rexp (-(S / 4))) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add b1 b2)
    _ = _ := by ring

/-- The boundary value in the first moment. -/
private def momentBoundary (S : ℝ) : ℝ :=
  3 / (2 * S) - 15 / (16 * S ^ 2) + (1 / 2 - 5 / (16 * S)) - 1 / 16 + S / 16 - S ^ 2 / 48

private theorem integral_mul_oddPart {S : ℝ} (hS : 0 < S) :
    ∫ u in (-1 : ℝ)..1, rexp (-(S / 2) * u ^ 2) * (u * oddPart S u) =
      (-(3 / (2 * S)) + 15 / (16 * S ^ 2)) * (∫ u in (-1 : ℝ)..1, rexp (-(S / 2) * u ^ 2)) +
        2 * momentBoundary S * rexp (-(S / 2)) := by
  have hd : ∀ u : ℝ, HasDerivAt
      (fun u => ((3 / (2 * S) - 15 / (16 * S ^ 2)) * u + (1 / 2 - 5 / (16 * S)) * u ^ 3 -
        1 / 16 * u ^ 5 + S / 16 * u ^ 7 - S ^ 2 / 48 * u ^ 9) * rexp (-(S / 2) * u ^ 2))
      (rexp (-(S / 2) * u ^ 2) * (u * oddPart S u) -
        (-(3 / (2 * S)) + 15 / (16 * S ^ 2)) * rexp (-(S / 2) * u ^ 2)) u := by
    intro u
    have e1 : HasDerivAt (fun u : ℝ => -(S / 2) * u ^ 2) (-(S / 2) * (2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).const_mul (-(S / 2))
    have e2 := (((((hasDerivAt_id u).const_mul (3 / (2 * S) - 15 / (16 * S ^ 2))).add
      ((hasDerivAt_pow 3 u).const_mul (1 / 2 - 5 / (16 * S)))).sub
        ((hasDerivAt_pow 5 u).const_mul (1 / 16))).add
          ((hasDerivAt_pow 7 u).const_mul (S / 16))).sub
            ((hasDerivAt_pow 9 u).const_mul (S ^ 2 / 48))
    refine (e2.mul e1.exp).congr_deriv ?_
    simp only [oddPart, Pi.add_apply, Pi.sub_apply, id_eq]
    push_cast
    field_simp
    ring
  have c1 : Continuous fun u : ℝ => rexp (-(S / 2) * u ^ 2) := by fun_prop
  have c2 : Continuous fun u : ℝ => rexp (-(S / 2) * u ^ 2) * (u * oddPart S u) := by
    unfold oddPart
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
    (fun u _ => hd u) ((c2.sub (c1.const_mul _)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (c2.intervalIntegrable _ _)
    ((c1.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul] at h
  rw [eq_add_of_sub_eq h, momentBoundary]
  norm_num
  ring

private theorem abs_momentBoundary_le {S : ℝ} (hS : 1 ≤ S) :
    |2 * momentBoundary S * rexp (-(S / 2))| ≤ 30720 / S ^ 2 * √(2 * π / S) := by
  have hS0 : 0 < S := one_pos.trans_le hS
  have hr := (sqrt_bounds hS).2.2
  have h := Real.pow_div_factorial_le_exp (x := S / 2) (by positivity) 5
  norm_num [Nat.factorial] at h
  have h1 : |momentBoundary S| ≤ 4 * S ^ 2 := by
    have a1 : 0 < 1 / S := by positivity
    have a2 : 1 / S ≤ 1 := (div_le_one hS0).2 hS
    have e : momentBoundary S = 3 / 2 * (1 / S) - 15 / 16 * (1 / S) ^ 2 +
        (1 / 2 - 5 / 16 * (1 / S)) - 1 / 16 + S / 16 - S ^ 2 / 48 := by
      rw [momentBoundary]
      field_simp
    rw [e]
    generalize 1 / S = t at *
    rw [abs_le]
    constructor <;> nlinarith
  have h2 : rexp (-(S / 2)) ≤ 3840 / S ^ 5 := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith
  rw [abs_mul, abs_mul, abs_two, abs_of_pos (Real.exp_pos _)]
  calc 2 * |momentBoundary S| * rexp (-(S / 2)) ≤ 2 * (4 * S ^ 2) * (3840 / S ^ 5) := by gcongr
    _ = 30720 / S ^ 2 * (1 / S) := by field_simp; norm_num
    _ ≤ _ := by gcongr

/-- The first moment of the saddle integrand. -/
private theorem weightedSaddle_one_sub {S : ℝ} (hS : 1 ≤ S) :
    ‖weightedSaddle 1 S - saddleIntegral S + (3 / (2 * S) * √(2 * π / S) : ℝ)‖ ≤
      3 * 10 ^ 9 / S ^ 2 * √(2 * π / S) := by
  have hS0 : 0 < S := one_pos.trans_le hS
  obtain ⟨s16, s4, -⟩ := sqrt_bounds hS
  have hr0 : 0 ≤ √(2 * π / S) := Real.sqrt_nonneg _
  have cE := continuous_saddle S
  have cG : Continuous fun u : ℝ =>
      (rexp (-(S / 2) * u ^ 2) * (evenPart S u + oddPart S u * I) : ℂ) := by
    unfold evenPart oddPart
    fun_prop
  have cu : Continuous fun u : ℝ => (-(u * I) : ℂ) := by fun_prop
  have h1 := norm_integral_sub_le
    (f := fun u : ℝ => -(u * I : ℂ) * cexp (-(S / 2) * u ^ 2 / (1 - u * I)))
    (g := fun u : ℝ => -(u * I : ℂ) *
      (rexp (-(S / 2) * u ^ 2) * (evenPart S u + oddPart S u * I)))
    (cu.mul cE) (cu.mul cG) (K := 8 * 10 ^ 8 / S ^ 2)
    (c := S / 16) (by positivity) (by positivity) fun u hu => by
      rw [← mul_sub, norm_mul, norm_neg, norm_mul, norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (norm_saddle_sub_le hS0 hu)
  have e1 : weightedSaddle 1 S - saddleIntegral S =
      ∫ u in (-1 : ℝ)..1, -(u * I : ℂ) * cexp (-(S / 2) * u ^ 2 / (1 - u * I)) := by
    rw [weightedSaddle, saddleIntegral, ← intervalIntegral.integral_sub
      ((continuous_weightedIntegrand 1 S).intervalIntegrable _ _) (cE.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [weightedIntegrand]
    ring
  have c2 : Continuous fun u : ℝ => rexp (-(S / 2) * u ^ 2) * (u * oddPart S u) := by
    unfold oddPart
    fun_prop
  have c3 : Continuous fun u : ℝ => rexp (-(S / 2) * u ^ 2) * (u * evenPart S u) := by
    unfold evenPart
    fun_prop
  have hodd : ∫ u in (-1 : ℝ)..1, rexp (-(S / 2) * u ^ 2) * (u * evenPart S u) = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1)
      (fun u : ℝ => rexp (-(S / 2) * u ^ 2) * (u * evenPart S u))
    have h2 : ∀ u : ℝ, rexp (-(S / 2) * (-u) ^ 2) * (-u * evenPart S (-u)) =
        -(rexp (-(S / 2) * u ^ 2) * (u * evenPart S u)) := fun u => by
      rw [neg_sq, evenPart, evenPart]
      ring
    simp only [h2, intervalIntegral.integral_neg, neg_neg] at h
    linarith
  have e2 : ∫ u in (-1 : ℝ)..1, -(u * I : ℂ) *
      (rexp (-(S / 2) * u ^ 2) * (evenPart S u + oddPart S u * I)) =
        ((∫ u in (-1 : ℝ)..1, rexp (-(S / 2) * u ^ 2) * (u * oddPart S u) : ℝ) : ℂ) := by
    have h : ∀ u : ℝ, -(u * I : ℂ) * (rexp (-(S / 2) * u ^ 2) * (evenPart S u + oddPart S u * I)) =
        ((rexp (-(S / 2) * u ^ 2) * (u * oddPart S u) : ℝ) : ℂ) -
          ((rexp (-(S / 2) * u ^ 2) * (u * evenPart S u) : ℝ) : ℂ) * I := fun u => by
      simp only [ofReal_mul]
      linear_combination (-(u * rexp (-(S / 2) * u ^ 2) * oddPart S u : ℂ)) * I_sq
    have d2 : Continuous fun u : ℝ => ((rexp (-(S / 2) * u ^ 2) * (u * oddPart S u) : ℝ) : ℂ) :=
      continuous_ofReal.comp c2
    have d3 : Continuous fun u : ℝ =>
        ((rexp (-(S / 2) * u ^ 2) * (u * evenPart S u) : ℝ) : ℂ) * I :=
      (continuous_ofReal.comp c3).mul continuous_const
    simp only [h]
    rw [intervalIntegral.integral_sub (d2.intervalIntegrable _ _) (d3.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, hodd, ofReal_zero, zero_mul, sub_zero]
  have h2 := gaussian_tail hS0
  have h3 := abs_momentBoundary_le hS
  rw [← e1, e2, integral_mul_oddPart hS0] at h1
  generalize (∫ u in (-1 : ℝ)..1, rexp (-(S / 2) * u ^ 2)) = M at *
  generalize 2 * momentBoundary S * rexp (-(S / 2)) = B at *
  generalize √(2 * π / S) = r at *
  generalize weightedSaddle 1 S - saddleIntegral S = X at *
  have h4 : |M - r| ≤ 64 / S ^ 2 * r := h2.trans (by
    calc 32 / S ^ 2 * √(π / (S / 4)) ≤ 32 / S ^ 2 * (2 * r) := by gcongr
      _ = _ := by ring)
  have hS2 : 1 ≤ S ^ 2 := one_le_pow₀ hS
  have h5 : |(-(3 / (2 * S)) + 15 / (16 * S ^ 2)) * M + B + 3 / (2 * S) * r| ≤
      40000 / S ^ 2 * r := by
    have e : (-(3 / (2 * S)) + 15 / (16 * S ^ 2)) * M + B + 3 / (2 * S) * r =
        (-(3 / (2 * S)) + 15 / (16 * S ^ 2)) * (M - r) + B + 15 / (16 * S ^ 2) * r := by ring
    have h6 : |(-(3 / (2 * S)) + 15 / (16 * S ^ 2))| ≤ 3 := by
      have a1 : 0 < 1 / S := by positivity
      have a2 : 1 / S ≤ 1 := (div_le_one hS0).2 hS
      have e : -(3 / (2 * S)) + 15 / (16 * S ^ 2) = -(3 / 2) * (1 / S) + 15 / 16 * (1 / S) ^ 2 := by
        field_simp
      rw [e]
      generalize 1 / S = t at *
      rw [abs_le]
      constructor <;> nlinarith
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 15 / (16 * S ^ 2) * r by positivity)]
    calc _ ≤ 3 * (64 / S ^ 2 * r) + 30720 / S ^ 2 * r + 15 / (16 * S ^ 2) * r := by gcongr
      _ = (192 + 30720 + 15 / 16) / S ^ 2 * r := by field_simp; ring
      _ ≤ _ := by gcongr; norm_num
  have e3 : X + (3 / (2 * S) * r : ℝ) =
      (X - (((-(3 / (2 * S)) + 15 / (16 * S ^ 2)) * M + B : ℝ) : ℂ)) +
        (((-(3 / (2 * S)) + 15 / (16 * S ^ 2)) * M + B + 3 / (2 * S) * r : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e3]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ 8 * 10 ^ 8 / S ^ 2 * (3 * r) + 40000 / S ^ 2 * r :=
        add_le_add (h1.trans (by gcongr)) h5
    _ = (24 * 10 ^ 8 + 40000) / S ^ 2 * r := by ring
    _ ≤ _ := by gcongr; norm_num

/-- **The saddle integral with a power.** For every `k`, uniformly in `S ≥ 1`,
`∫ (1 - iu)^k exp (...) = √(2π / S) (1 - (4 (k + 1)² - 1) / (8 S) + O(S⁻²))`. -/
theorem exists_weightedSaddle_sub_le (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ S : ℝ, 1 ≤ S →
      ‖weightedSaddle k S - (√(2 * π / S) * (1 - saddleCoeff k / S) : ℝ)‖ ≤
        C / S ^ 2 * √(2 * π / S) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    refine ⟨25 * 10 ^ 8, by positivity, fun S hS => ?_⟩
    have e : 1 - saddleCoeff 0 / S = 1 - 3 / (8 * S) := by
      rw [saddleCoeff]
      push_cast
      field_simp
      norm_num
    rw [weightedSaddle_zero, e]
    exact norm_saddleIntegral_sub_le hS
  | one =>
    refine ⟨25 * 10 ^ 8 + 3 * 10 ^ 9, by positivity, fun S hS => ?_⟩
    have e : weightedSaddle 1 S - (√(2 * π / S) * (1 - saddleCoeff 1 / S) : ℝ) =
        (saddleIntegral S - (√(2 * π / S) * (1 - 3 / (8 * S)) : ℝ)) +
          (weightedSaddle 1 S - saddleIntegral S + (3 / (2 * S) * √(2 * π / S) : ℝ)) := by
      rw [saddleCoeff]
      push_cast
      ring
    rw [e]
    refine (norm_add_le_of_le (norm_saddleIntegral_sub_le hS)
      (weightedSaddle_one_sub hS)).trans (le_of_eq ?_)
    ring
  | more k h0 h1 =>
    obtain ⟨C₀, hC₀, h0⟩ := h0
    obtain ⟨C₁, hC₁, h1⟩ := h1
    have hc : 0 ≤ saddleCoeff (k + 1) := by
      rw [saddleCoeff]
      push_cast
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    refine ⟨C₀ + 2 * (k + 2) * C₁ + 32 * 2 ^ (k + 4) + 2 * (k + 2) * saddleCoeff (k + 1),
      by positivity, fun S hS => ?_⟩
    have hS0 : 0 < S := one_pos.trans_le hS
    have hr := (sqrt_bounds hS).2.2
    have hb := weightedSaddle_add_two k hS0
    specialize h0 S hS
    specialize h1 S hS
    have hr0 : 0 ≤ √(2 * π / S) := Real.sqrt_nonneg _
    generalize √(2 * π / S) = r at *
    have hexp : rexp (-(S / 4)) ≤ 32 / S ^ 2 := by
      have h := Real.pow_div_factorial_le_exp (x := S / 4) (by positivity) 2
      norm_num [Nat.factorial] at h
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    have e : weightedSaddle (k + 2) S - (r * (1 - saddleCoeff (k + 2) / S) : ℝ) =
        (weightedSaddle k S - (r * (1 - saddleCoeff k / S) : ℝ)) -
          (2 * (k + 2) / S : ℝ) *
            (weightedSaddle (k + 1) S - (r * (1 - saddleCoeff (k + 1) / S) : ℝ)) +
          (weightedSaddle (k + 2) S - weightedSaddle k S +
            (2 * (k + 2) / S : ℝ) * weightedSaddle (k + 1) S) +
          ((2 * (k + 2) * saddleCoeff (k + 1) / S ^ 2 * r : ℝ) : ℂ) := by
      have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS0.ne'
      simp only [saddleCoeff]
      push_cast
      field_simp
      ring
    rw [e]
    have b1 : ‖((2 * (k + 2) / S : ℝ) : ℂ) *
        (weightedSaddle (k + 1) S - (r * (1 - saddleCoeff (k + 1) / S) : ℝ))‖ ≤
          2 * (k + 2) * C₁ / S ^ 2 * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ 2 * (k + 2) / 1 * (C₁ / S ^ 2 * r) := by gcongr
        _ = _ := by ring
    have b2 := hb.trans (show 2 ^ (k + 4) / S * rexp (-(S / 4)) ≤
        32 * 2 ^ (k + 4) / S ^ 2 * r by
      calc _ ≤ 2 ^ (k + 4) / S * (32 / S ^ 2) := by gcongr
        _ = 32 * 2 ^ (k + 4) / S ^ 2 * (1 / S) := by field_simp
        _ ≤ _ := by gcongr)
    have b3 : ‖((2 * (k + 2) * saddleCoeff (k + 1) / S ^ 2 * r : ℝ) : ℂ)‖ ≤
        2 * (k + 2) * saddleCoeff (k + 1) / S ^ 2 * r := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine (norm_add_le_of_le (norm_add_le_of_le (norm_sub_le_of_le h0 b1) b2) b3).trans
      (le_of_eq ?_)
    ring

/-! ## The two arcs -/

section Arcs

variable {b : ℕ → ℝ} {J : ℍ → ℂ} {j : ℕ}

/-- For a function of weight `-2j` the quantity `|J(τ)| / (Im τ)^j` is invariant under `SL₂(ℤ)`. -/
theorem norm_div_im_pow_smul
    (hJ : ∀ τ : ℍ, HasSum (fun k => (b k : ℂ) * 𝕢 1 τ ^ k) (𝕢 1 τ * J τ))
    (hS : ∀ τ : ℍ, J (ModularGroup.S • τ) = (τ : ℂ) ^ (-(2 * j : ℤ)) * J τ)
    (γ : SL(2, ℤ)) (τ : ℍ) : ‖J (γ • τ)‖ / (γ • τ).im ^ j = ‖J τ‖ / τ.im ^ j := by
  have hT' : ∀ τ : ℍ, ‖J (ModularGroup.T • τ)‖ / (ModularGroup.T • τ).im ^ j =
      ‖J τ‖ / τ.im ^ j := fun τ => by
    have hq : 𝕢 1 ((ModularGroup.T • τ : ℍ) : ℂ) = 𝕢 1 (τ : ℂ) := by
      rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, add_comm]
      simp [Function.Periodic.qParam, mul_add, Complex.exp_add]
    have h := hJ (ModularGroup.T • τ)
    rw [hq] at h
    rw [mul_left_cancel₀ (Function.Periodic.qParam_ne_zero _) (h.unique (hJ τ)),
      UpperHalfPlane.modular_T_smul, UpperHalfPlane.vadd_im]
  have hS' : ∀ τ : ℍ, ‖J (ModularGroup.S • τ)‖ / (ModularGroup.S • τ).im ^ j =
      ‖J τ‖ / τ.im ^ j := fun τ => by
    have h0 : 0 < ‖(τ : ℂ)‖ := norm_pos_iff.2 τ.ne_zero
    have hy := τ.im_pos
    rw [hS, norm_mul, norm_zpow, ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_S,
      Complex.normSq_eq_norm_sq, _root_.zpow_neg, div_pow, ← pow_mul,
      show (2 * j : ℤ) = ((2 * j : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    field_simp
  have hγ : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  induction hγ using Subgroup.closure_induction generalizing τ with
  | one => rw [one_smul]
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact hS' τ
    · exact hT' τ
  | mul x y _ _ hx hy => rw [mul_smul, hx, hy]
  | inv x _ hx => rw [← hx, smul_inv_smul]

/-- The polar term with the automorphy factor `τ^(2j)`. -/
private def weightedPolar (j : ℕ) (s x : ℝ) : ℂ := (x + s⁻¹ * I) ^ (2 * j) * polarTerm s x

private theorem continuous_weightedPolar (j : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous (weightedPolar j s) := by
  have h : Continuous fun x : ℝ => (x + s⁻¹ * I : ℂ) ^ (2 * j) := by fun_prop
  exact h.mul (continuous_polarTerm hs)

private theorem integral_weightedPolar (j : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ x in (-s⁻¹ : ℝ)..s⁻¹, weightedPolar j s x =
      (((-1) ^ j * s⁻¹ ^ (2 * j + 1) * rexp (4 * π * s) : ℝ) : ℂ) *
        weightedSaddle (2 * j) (4 * π * s) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := -1) (b := 1) (weightedPolar j s) s⁻¹
  rw [mul_neg, mul_one] at h
  have hIj : I ^ (2 * j) = (-1) ^ j := by rw [pow_mul, I_sq]
  rw [← h, weightedSaddle, Complex.real_smul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have e : ((s⁻¹ * u : ℝ) : ℂ) + s⁻¹ * I = s⁻¹ * (I * (1 - u * I)) := by
    push_cast
    linear_combination ((s : ℂ)⁻¹ * u) * I_sq
  simp only [weightedPolar, polarTerm, weightedIntegrand]
  rw [e, mul_pow, mul_pow, hIj, ← e, ofReal_mul s⁻¹ u, saddle_exponent hs, Complex.exp_add]
  push_cast
  ring

/-- **Both arcs, for weight `-2j`.** The coefficient of `qⁿ` is
`(-1)^j n^(-(2j+1)/2) exp S` times the saddle integral, up to `O(exp (3 S / 4))`, where
`S = 4π √n`. -/
theorem coefficient_sub_weightedSaddle_le (h0 : b 0 = 1)
    (hJ : ∀ τ : ℍ, HasSum (fun k => (b k : ℂ) * 𝕢 1 τ ^ k) (𝕢 1 τ * J τ))
    (hS : ∀ τ : ℍ, J (ModularGroup.S • τ) = (τ : ℂ) ^ (-(2 * j : ℤ)) * J τ) :
    ∃ D, 0 ≤ D ∧ ∀ n : ℕ, 4 ≤ n →
      ‖(b (n + 1) : ℂ) - (((-1) ^ j * (√n)⁻¹ ^ (2 * j + 1) * rexp (4 * π * √n) : ℝ) : ℂ) *
        weightedSaddle (2 * j) (4 * π * √n)‖ ≤ D * rexp (3 * π * √n) := by
  obtain ⟨C, hC, hreg⟩ := exists_regular_bounds h0 hJ
  refine ⟨1 + C, by positivity, fun n hn => ?_⟩
  set s := √(n : ℝ) with hs
  have hsn : s ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hs2 : 2 ≤ s := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hn)
  have hs0 : 0 < s := by linarith
  have hy : 0 < s⁻¹ := inv_pos.2 hs0
  have hy2 : s⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos hs2
  have hπ := Real.pi_pos
  obtain ⟨hfc, hfi⟩ := coefficient_eq_integral hJ hy n
  set f : ℝ → ℂ := fun x => J (point hy x) * (𝕢 1 (point hy x : ℂ) ^ n)⁻¹ with hf
  have hq : ∀ x, ‖(𝕢 1 (point hy x : ℂ) ^ n)⁻¹‖ = rexp (2 * π * s) := fun x => by
    rw [norm_inv, norm_pow, norm_q_point, ← Real.exp_natCast_mul, ← Real.exp_neg, ← hsn]
    congr 1
    field_simp
  have hexp : rexp (2 * π * s) ≤ rexp (3 * π * s) := by
    rw [Real.exp_le_exp]
    nlinarith
  -- the minor arc
  have hminor : ∀ x : ℝ, s⁻¹ ≤ |x| → |x| ≤ 1 / 2 → ‖f x‖ ≤ (1 + C) * rexp (3 * π * s) := by
    intro x h1 h2
    obtain ⟨γ, hγ⟩ := ModularGroup.exists_one_half_le_im_smul (point hy x)
    have h3 := (hreg _ hγ).2
    have h4 := im_smul_le (τ := point hy x) (by rwa [point_im, point_re])
      (by rwa [point_re]) γ
    have hinv := norm_div_im_pow_smul hJ hS γ (point hy x)
    rw [point_im] at h4 hinv
    have h5 : 2 * π * (γ • point hy x).im ≤ π * s := by
      refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
      field_simp
    have h6 : ‖J (point hy x)‖ ≤ ‖J (γ • point hy x)‖ := by
      have hle : s⁻¹ ^ j ≤ (γ • point hy x).im ^ j :=
        pow_le_pow_left₀ hy.le (hy2.trans hγ) j
      have hp : 0 < (γ • point hy x).im ^ j := pow_pos (UpperHalfPlane.im_pos _) j
      rw [div_eq_div_iff hp.ne' (pow_pos hy j).ne'] at hinv
      refine le_of_mul_le_mul_right ?_ hp
      rw [← hinv]
      exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    rw [hf, norm_mul, hq]
    calc ‖J (point hy x)‖ * rexp (2 * π * s)
        ≤ ((1 + C) * rexp (π * s)) * rexp (2 * π * s) := by
          gcongr
          exact (h6.trans h3).trans (by gcongr)
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
  -- the major arc
  have hmajor : ∀ x : ℝ, |x| ≤ s⁻¹ → ‖f x - weightedPolar j s x‖ ≤ (1 + C) * rexp (3 * π * s) := by
    intro x hx
    have hx2 : x ^ 2 ≤ s⁻¹ ^ 2 := by
      rw [← sq_abs]
      gcongr
    have hcoe : ((point hy x : ℍ) : ℂ) = x + s⁻¹ * I := by
      change (x + ((s⁻¹ : ℝ) : ℂ) * I : ℂ) = _
      push_cast
      rfl
    have hsq : Complex.normSq (point hy x : ℂ) = x ^ 2 + s⁻¹ ^ 2 := by
      rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, point_re, point_im]
      ring
    have hτ1 : ‖((point hy x : ℍ) : ℂ)‖ ≤ 1 := by
      have h1 : ‖((point hy x : ℍ) : ℂ)‖ ^ 2 ≤ 1 := by
        rw [← Complex.normSq_eq_norm_sq, hsq]
        nlinarith
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1
    have him : 1 / 2 ≤ (ModularGroup.S • point hy x).im := by
      rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_S, hsq, point_im,
        div_le_div_iff₀ two_pos (by positivity)]
      nlinarith
    have h3 := (hreg _ him).1
    have hJx : J (point hy x) = ((point hy x : ℍ) : ℂ) ^ (2 * j) *
        J (ModularGroup.S • point hy x) := by
      have hne : ((point hy x : ℍ) : ℂ) ^ (2 * j) ≠ 0 := pow_ne_zero _ (UpperHalfPlane.ne_zero _)
      rw [hS, _root_.zpow_neg, show (2 * j : ℤ) = ((2 * j : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast, mul_inv_cancel_left₀ hne]
    have h4 : (𝕢 1 ((ModularGroup.S • point hy x : ℍ) : ℂ))⁻¹ =
        cexp (2 * π * I / (x + s⁻¹ * I)) := by
      rw [UpperHalfPlane.modular_S_smul]
      change (cexp (2 * π * I * (-((point hy x : ℍ) : ℂ))⁻¹ / (1 : ℝ)))⁻¹ = _
      rw [hcoe, ← Complex.exp_neg, ofReal_one, div_one, inv_neg, mul_neg, neg_neg, div_eq_mul_inv]
    have h5 : polarTerm s x = cexp (2 * π * I / (x + s⁻¹ * I)) *
        (𝕢 1 (point hy x : ℂ) ^ n)⁻¹ := by
      rw [polarTerm, sub_eq_add_neg, Complex.exp_add]
      congr 1
      change _ = (cexp (2 * π * I * ((point hy x : ℍ) : ℂ) / (1 : ℝ)) ^ n)⁻¹
      rw [hcoe, ← Complex.exp_natCast_mul, ← Complex.exp_neg, ← ofReal_natCast n, ← hsn]
      congr 1
      push_cast
      ring
    rw [h4] at h3
    have e : f x - weightedPolar j s x = ((point hy x : ℍ) : ℂ) ^ (2 * j) *
        ((J (ModularGroup.S • point hy x) - cexp (2 * π * I / (x + s⁻¹ * I))) *
          (𝕢 1 (point hy x : ℂ) ^ n)⁻¹) := by
      rw [weightedPolar, h5, ← hcoe, hf]
      simp only
      rw [hJx]
      ring
    rw [e, norm_mul, norm_mul, hq, norm_pow]
    refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hτ1)).trans ?_
    gcongr
    linarith
  have hfint : ∀ a c : ℝ, IntervalIntegrable f volume a c := fun a c => hfc.intervalIntegrable a c
  have hgint := (continuous_weightedPolar j hs0).intervalIntegrable (μ := volume) (-s⁻¹) s⁻¹
  have hsplit : (∫ x in (-(1 / 2) : ℝ)..(1 / 2), f x) -
      ∫ x in (-s⁻¹ : ℝ)..s⁻¹, weightedPolar j s x =
      (∫ x in (-(1 / 2) : ℝ)..(-s⁻¹), f x) +
        (∫ x in (-s⁻¹ : ℝ)..s⁻¹, (f x - weightedPolar j s x)) + ∫ x in s⁻¹..(1 / 2), f x := by
    rw [intervalIntegral.integral_sub (hfint _ _) hgint,
      ← intervalIntegral.integral_add_adjacent_intervals (hfint (-(1 / 2)) (-s⁻¹)) (hfint _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hfint (-s⁻¹) s⁻¹) (hfint _ _)]
    ring
  rw [← hfi, ← integral_weightedPolar j hs0, hsplit]
  generalize hE : (1 + C) * rexp (3 * π * s) = E at *
  have i1 := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (C := E)
    (a := -(1 / 2)) (b := -s⁻¹) fun x hx => by
      rw [Set.uIoc_of_le (by linarith)] at hx
      have : |x| = -x := abs_of_nonpos (by linarith [hx.2])
      exact hminor x (by linarith [hx.2]) (by linarith [hx.1])
  have i2 := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => f x - weightedPolar j s x) (C := E) (a := -s⁻¹) (b := s⁻¹) fun x hx => by
      rw [Set.uIoc_of_le (by linarith)] at hx
      exact hmajor x (abs_le.2 ⟨hx.1.le, hx.2⟩)
  have i3 := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (C := E)
    (a := s⁻¹) (b := 1 / 2) fun x hx => by
      rw [Set.uIoc_of_le hy2] at hx
      have : |x| = x := abs_of_nonneg (by linarith [hx.1])
      exact hminor x (by linarith [hx.1]) (by linarith [hx.2])
  rw [abs_of_nonneg (by linarith)] at i1 i2 i3
  refine (norm_add₃_le).trans ?_
  linarith

/-! ## The asymptotic expansion -/

/-- The leading term `√(2π) (4π)^(1 - w) exp S S^(w - 3/2)` for the weight `w = -2j`. -/
def weightedLeadingTerm (j : ℕ) (S : ℝ) : ℝ :=
  √(2 * π) * (4 * π) ^ (2 * j + 1) * rexp S * S ^ (-(2 * j + 3 / 2) : ℝ)

/-- The leading term is positive. -/
theorem weightedLeadingTerm_pos (j : ℕ) {S : ℝ} (hS : 0 < S) : 0 < weightedLeadingTerm j S := by
  unfold weightedLeadingTerm
  positivity

private theorem weightedLeadingTerm_eq (j : ℕ) {S : ℝ} (hS : 0 < S) :
    weightedLeadingTerm j S = (4 * π / S) ^ (2 * j + 1) * rexp S * √(2 * π / S) := by
  have e : S ^ (-(2 * j + 3 / 2) : ℝ) = (S ^ (2 * j + 1) * √S)⁻¹ := by
    rw [Real.rpow_neg hS.le, show (2 * j + 3 / 2 : ℝ) = ((2 * j + 1 : ℕ) : ℝ) + 1 / 2 by
      push_cast; ring, Real.rpow_add hS, Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [weightedLeadingTerm, e, Real.sqrt_div (by positivity), div_pow]
  have : √S ≠ 0 := (Real.sqrt_pos.2 hS).ne'
  field_simp

/-- For weight zero this is `PolarContour.leadingTerm`. -/
theorem weightedLeadingTerm_zero (S : ℝ) : weightedLeadingTerm 0 S = leadingTerm S := by
  have e1 : π ^ (3 / 2 : ℝ) = π * √π := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have e2 : (-(2 * ((0 : ℕ) : ℝ) + 3 / 2) : ℝ) = -(3 / 2) := by norm_num
  rw [weightedLeadingTerm, leadingTerm, e1, e2, Real.sqrt_mul two_pos.le]
  ring

private theorem exists_exp_le (j : ℕ) : ∃ K, 0 ≤ K ∧ ∀ S : ℝ, 1 ≤ S →
    rexp (3 / 4 * S) ≤ K / S ^ 2 * weightedLeadingTerm j S := by
  refine ⟨(2 * j + 4).factorial * 4 ^ (2 * j + 4), by positivity, fun S hS => ?_⟩
  have hS0 : 0 < S := one_pos.trans_le hS
  have h1 := (sqrt_bounds hS).2.2
  have h2 := Real.pow_div_factorial_le_exp (x := S / 4) (by positivity) (2 * j + 4)
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h2
  generalize hK : ((2 * j + 4).factorial * 4 ^ (2 * j + 4) : ℝ) = K at *
  have hK' : (4 ^ (2 * j + 4) * (2 * j + 4).factorial : ℝ) = K := by rw [← hK, mul_comm]
  have hK0 : 0 ≤ K := by rw [← hK]; positivity
  rw [hK'] at h2
  have h3 : (1 / S) ^ (2 * j + 1) * rexp S * (1 / S) ≤ weightedLeadingTerm j S := by
    rw [weightedLeadingTerm_eq j hS0]
    gcongr
    linarith [Real.pi_gt_three]
  calc rexp (3 / 4 * S) = rexp (3 / 4 * S) * S ^ (2 * j + 4) / S ^ (2 * j + 4) := by field_simp
    _ ≤ rexp (3 / 4 * S) * (rexp (S / 4) * K) / S ^ (2 * j + 4) := by gcongr
    _ = K * (rexp (3 / 4 * S) * rexp (S / 4)) / S ^ (2 * j + 4) := by ring
    _ = K / S ^ 2 * ((1 / S) ^ (2 * j + 1) * rexp S * (1 / S)) := by
      rw [← Real.exp_add, show 3 / 4 * S + S / 4 = S by ring, one_div, inv_pow]
      field_simp
      ring
    _ ≤ _ := by gcongr

/-- **Two terms of the expansion for weight `w = -2j`.** Let `b` be real with `b(0) = 1`, let
`J = q⁻¹ ∑ₖ b(k) qᵏ` on the upper half plane, and let `J(-1/τ) = τ^(-2j) J(τ)`. With `S = 4π √n`,

`b(n + 1) = (-1)^j √(2π) (4π)^(2j+1) exp S S^(-2j-3/2) (1 - (4 (2j+1)² - 1) / (8 S) + O(S⁻²))`,

uniformly in `n ≥ 4`, that is for contour height `1/√n ≤ 1/2`. Instance: `1/Δ` for `j = 6`
(`exists_coloredPartition_expansion`). For `j = 0` this is
`PolarContour.exists_coefficient_expansion`, by `weightedLeadingTerm_zero`. -/
theorem exists_weighted_coefficient_expansion (h0 : b 0 = 1)
    (hJ : ∀ τ : ℍ, HasSum (fun k => (b k : ℂ) * 𝕢 1 τ ^ k) (𝕢 1 τ * J τ))
    (hS : ∀ τ : ℍ, J (ModularGroup.S • τ) = (τ : ℂ) ^ (-(2 * j : ℤ)) * J τ) :
    ∃ C, ∀ n : ℕ, 4 ≤ n →
      |b (n + 1) / weightedLeadingTerm j (4 * π * √n) -
        (-1) ^ j * (1 - (4 * (2 * j + 1) ^ 2 - 1) / (8 * (4 * π * √n)))| ≤
          C / (4 * π * √n) ^ 2 := by
  obtain ⟨D, hD, h⟩ := coefficient_sub_weightedSaddle_le h0 hJ hS
  obtain ⟨K, hK, hexp⟩ := exists_exp_le j
  obtain ⟨C, hC, hsad⟩ := exists_weightedSaddle_sub_le (2 * j)
  refine ⟨D * K + C, fun n hn => ?_⟩
  have hs2 : 2 ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hn)
  specialize h n hn
  have hT1 : 1 ≤ 4 * π * √(n : ℝ) := by nlinarith [Real.pi_gt_three]
  have hy : (√(n : ℝ))⁻¹ = 4 * π / (4 * π * √(n : ℝ)) := by
    have := Real.pi_pos
    field_simp
  have h3 : 3 * π * √(n : ℝ) = 3 / 4 * (4 * π * √(n : ℝ)) := by ring
  rw [hy, h3] at h
  generalize 4 * π * √(n : ℝ) = T at *
  have hT0 : 0 < T := one_pos.trans_le hT1
  have hL := weightedLeadingTerm_pos j hT0
  have hI := hsad T hT1
  have hc : saddleCoeff (2 * j) / T = (4 * (2 * j + 1) ^ 2 - 1) / (8 * T) := by
    rw [saddleCoeff]
    push_cast
    field_simp
  rw [hc] at hI
  generalize (4 * (2 * j + 1) ^ 2 - 1) / (8 * T) = c at *
  have hA : ‖(((-1) ^ j * (4 * π / T) ^ (2 * j + 1) * rexp T : ℝ) : ℂ)‖ =
      (4 * π / T) ^ (2 * j + 1) * rexp T := by
    rw [Complex.norm_real, Real.norm_eq_abs, mul_assoc, abs_mul, abs_neg_one_pow, one_mul,
      abs_of_nonneg (by positivity)]
  have h4 : ‖(b (n + 1) : ℂ) - (weightedLeadingTerm j T * ((-1) ^ j * (1 - c)) : ℝ)‖ ≤
      D * (K / T ^ 2 * weightedLeadingTerm j T) + C / T ^ 2 * weightedLeadingTerm j T := by
    have e : (b (n + 1) : ℂ) - (weightedLeadingTerm j T * ((-1) ^ j * (1 - c)) : ℝ) =
        ((b (n + 1) : ℂ) - (((-1) ^ j * (4 * π / T) ^ (2 * j + 1) * rexp T : ℝ) : ℂ) *
          weightedSaddle (2 * j) T) +
          (((-1) ^ j * (4 * π / T) ^ (2 * j + 1) * rexp T : ℝ) : ℂ) *
            (weightedSaddle (2 * j) T - (√(2 * π / T) * (1 - c) : ℝ)) := by
      rw [weightedLeadingTerm_eq j hT0]
      push_cast
      ring
    rw [e]
    refine norm_add_le_of_le (h.trans (by gcongr; exact hexp T hT1)) ?_
    rw [norm_mul, hA]
    refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans (le_of_eq ?_)
    rw [weightedLeadingTerm_eq j hT0]
    ring
  rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h4
  have e2 : b (n + 1) / weightedLeadingTerm j T - (-1) ^ j * (1 - c) =
      (b (n + 1) - weightedLeadingTerm j T * ((-1) ^ j * (1 - c))) / weightedLeadingTerm j T := by
    field_simp
  rw [e2, abs_div, abs_of_pos hL, div_le_iff₀ hL]
  refine h4.trans (le_of_eq ?_)
  ring

/-- **The asymptotic formula for weight `-2j`**: with `S = 4π √n`, the quotient of `b(n + 1)` by
`√(2π) (4π)^(2j+1) exp S S^(-2j-3/2)` tends to `(-1)^j`. -/
theorem tendsto_weighted_coefficient_div (h0 : b 0 = 1)
    (hJ : ∀ τ : ℍ, HasSum (fun k => (b k : ℂ) * 𝕢 1 τ ^ k) (𝕢 1 τ * J τ))
    (hS : ∀ τ : ℍ, J (ModularGroup.S • τ) = (τ : ℂ) ^ (-(2 * j : ℤ)) * J τ) :
    Tendsto (fun n : ℕ => b (n + 1) / weightedLeadingTerm j (4 * π * √n)) atTop
      (𝓝 ((-1) ^ j)) := by
  obtain ⟨C, h⟩ := exists_weighted_coefficient_expansion h0 hJ hS
  have h1 : Tendsto (fun n : ℕ => C / (4 * π * √(n : ℝ)) ^ 2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_growth).const_div_atTop C
  have h2 : Tendsto (fun n : ℕ =>
      (-1 : ℝ) ^ j * (1 - (4 * (2 * j + 1) ^ 2 - 1) / (8 * (4 * π * √(n : ℝ))))) atTop
        (𝓝 ((-1) ^ j * (1 - 0))) :=
    (((tendsto_growth.const_mul_atTop (by norm_num)).const_div_atTop _).const_sub 1).const_mul _
  have h3 := squeeze_zero_norm' ((eventually_ge_atTop 4).mono fun n hn =>
    (Real.norm_eq_abs _).trans_le (h n hn)) h1
  simpa using h3.add h2

/-- **The logarithmic correction for weight `w = -2j` is `(w - 3/2) log S`**: with `S = 4π √n`,
`log |b(n + 1)| = S + (w - 3/2) log S + log (√(2π) (4π)^(1 - w)) + o(1)`. In Lean `Real.log x` is
`log |x|`, so no sign condition on `b` is needed. -/
theorem tendsto_log_weighted_coefficient (h0 : b 0 = 1)
    (hJ : ∀ τ : ℍ, HasSum (fun k => (b k : ℂ) * 𝕢 1 τ ^ k) (𝕢 1 τ * J τ))
    (hS : ∀ τ : ℍ, J (ModularGroup.S • τ) = (τ : ℂ) ^ (-(2 * j : ℤ)) * J τ) :
    Tendsto (fun n : ℕ => Real.log (b (n + 1)) - 4 * π * √n -
      (-(2 * j : ℝ) - 3 / 2) * Real.log (4 * π * √n)) atTop
        (𝓝 (Real.log (√(2 * π) * (4 * π) ^ (2 * j + 1)))) := by
  have h := tendsto_weighted_coefficient_div h0 hJ hS
  have hne : ((-1 : ℝ) ^ j) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h1 := (h.log hne).add_const (Real.log (√(2 * π) * (4 * π) ^ (2 * j + 1)))
  rw [Real.log_pow, Real.log_neg_eq_log, Real.log_one, mul_zero, zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [h.eventually_ne hne, tendsto_growth.eventually_gt_atTop 0] with n hn hT
  generalize 4 * π * √(n : ℝ) = T at *
  have hL := weightedLeadingTerm_pos j hT
  have hbn : b (n + 1) ≠ 0 := fun h => hn (by rw [h, zero_div])
  rw [Real.log_div hbn hL.ne', weightedLeadingTerm, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_rpow hT]
  ring

/-- If the coefficients are nonnegative, then `j` is even, that is, the weight is divisible by 4. -/
theorem even_of_nonneg (hb : ∀ k, 0 ≤ b k) (h0 : b 0 = 1)
    (hJ : ∀ τ : ℍ, HasSum (fun k => (b k : ℂ) * 𝕢 1 τ ^ k) (𝕢 1 τ * J τ))
    (hS : ∀ τ : ℍ, J (ModularGroup.S • τ) = (τ : ℂ) ^ (-(2 * j : ℤ)) * J τ) : Even j := by
  by_contra hj
  have h := ge_of_tendsto (tendsto_weighted_coefficient_div h0 hJ hS) (b := 0)
    ((eventually_gt_atTop 0).mono fun n hn => div_nonneg (hb _)
      (weightedLeadingTerm_pos j (by positivity)).le)
  rw [(Nat.not_even_iff_odd.1 hj).neg_one_pow] at h
  linarith

end Arcs

/-! ## The function `1/Δ` -/

section Discriminant

open ModularForm LatticeCharacterGrowth
open PowerSeries (coeff)

/-- The coefficients of `q/Δ = ∏ (1 - qᵐ)^(-24)`: the numbers of partitions into parts of 24
colours. -/
def coloredPartition (k : ℕ) : ℕ := coeff k (partitionSeries ^ 24)

/-- The first values are `1`, `24` and `324`. -/
theorem coloredPartition_values :
    coloredPartition 0 = 1 ∧ coloredPartition 1 = 24 ∧ coloredPartition 2 = 324 := by
  obtain ⟨h0, h1, h2⟩ := coeff_partitionSeries_pow 24
  exact ⟨h0, h1, by unfold coloredPartition; omega⟩

/-- **The expansion of `1/Δ`**: `1/Δ(τ) = q⁻¹ ∑ₖ p₂₄(k) qᵏ` on the upper half plane. -/
theorem hasSum_coloredPartition (τ : ℍ) :
    HasSum (fun k => (((coloredPartition k : ℕ) : ℝ) : ℂ) * 𝕢 1 τ ^ k)
      (𝕢 1 τ * (discriminant τ)⁻¹) := by
  have hq : ‖𝕢 1 (τ : ℂ)‖ < 1 := by exact_mod_cast norm_qParam_lt_one 1 τ
  have hP : HasSum (fun n => ((coeff n partitionSeries : ℕ) : ℂ) * 𝕢 1 τ ^ n)
      (∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (n + 1)))⁻¹ := by
    simpa [partitionSeries] using hasSum_partition hq
  have hΔ : discriminant τ = 𝕢 1 τ * (∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (n + 1))) ^ 24 := by
    rw [← (multipliable_one_sub_pow hq).tprod_pow]
    exact discriminant_eq_q_prod τ
  have hq0 : 𝕢 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [hΔ, mul_inv, mul_inv_cancel_left₀ hq0, ← inv_pow]
  simp only [ofReal_natCast]
  exact hasSum_coeff_pow hP 24

/-- `1/Δ` has weight `-12`. -/
theorem discriminant_inv_S_smul (τ : ℍ) :
    (discriminant (ModularGroup.S • τ))⁻¹ =
      (τ : ℂ) ^ (-(2 * (6 : ℕ) : ℤ)) * (discriminant τ)⁻¹ := by
  have h := congrFun discriminant_S_invariant τ
  rw [SL_slash_apply, ModularGroup.denom_S] at h
  have h0 : (τ : ℂ) ^ (-12 : ℤ) ≠ 0 := zpow_ne_zero _ τ.ne_zero
  have e : (-(2 * (6 : ℕ) : ℤ)) = -12 := by norm_num
  rw [e, ← h, mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ h0, mul_one]

/-- **The numbers of 24-coloured partitions.** With `S = 4π √n` and uniformly in `n ≥ 4`,
`p₂₄(n + 1) = √(2π) (4π)¹³ exp S S^(-27/2) (1 - 675 / (8 S) + O(S⁻²))`. -/
theorem exists_coloredPartition_expansion :
    ∃ C, ∀ n : ℕ, 4 ≤ n →
      |(coloredPartition (n + 1) : ℝ) /
          (√(2 * π) * (4 * π) ^ 13 * rexp (4 * π * √n) * (4 * π * √n) ^ (-(27 / 2) : ℝ)) -
        (1 - 675 / (8 * (4 * π * √n)))| ≤ C / (4 * π * √n) ^ 2 := by
  obtain ⟨C, hC⟩ := exists_weighted_coefficient_expansion (j := 6)
    (b := fun k => (coloredPartition k : ℝ)) (J := fun τ => (discriminant τ)⁻¹)
    (by simp [coloredPartition_values.1]) hasSum_coloredPartition discriminant_inv_S_smul
  refine ⟨C, fun n hn => ?_⟩
  have h := hC n hn
  rw [weightedLeadingTerm] at h
  norm_num at h ⊢
  exact h

/-- **The logarithm of the numbers of 24-coloured partitions**, the coefficients of `1/Δ`: with
`S = 4π √n`, `log p₂₄(n + 1) = S - (27/2) log S + log (√(2π) (4π)¹³) + o(1)`. The coefficient is
`w - 3/2` for the weight `w = -12`. -/
theorem tendsto_log_coloredPartition :
    Tendsto (fun n : ℕ => Real.log (coloredPartition (n + 1)) - 4 * π * √n +
      27 / 2 * Real.log (4 * π * √n)) atTop (𝓝 (Real.log (√(2 * π) * (4 * π) ^ 13))) := by
  have h := tendsto_log_weighted_coefficient (j := 6)
    (b := fun k => (coloredPartition k : ℝ)) (J := fun τ => (discriminant τ)⁻¹)
    (by simp [coloredPartition_values.1]) hasSum_coloredPartition discriminant_inv_S_smul
  refine h.congr fun n => ?_
  push_cast
  ring

end Discriminant

end SKEFTHawking.WeightedContour
