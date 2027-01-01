import Mathlib

/-!
# Coefficient asymptotics from one saddle point

Let `J(τ) = q⁻¹ ∑ₖ b(k) qᵏ`, `q = exp (2πiτ)`, converge on the upper half plane, with real
coefficients `b(k)` of any sign and `b(0) = 1`, and let `J(-1/τ) = J(τ)`. The coefficient of `qⁿ`
in `J` is `b(n + 1)`. With `S = 4π √n`, one contour integral at height `y = 1/√n` gives

`b(n + 1) = 4√2 π^(3/2) exp S S^(-3/2) (1 - 3 / (8 S) + O(S⁻²))`.

* `norm_saddleIntegral_sub_le`: the integral at the saddle, with an explicit remainder.
* `smul_eq_of_expansion`: invariance under `SL₂(ℤ)` from the series and the inversion.
* `exists_regular_bounds`, `im_smul_le`: `J - q⁻¹` is bounded at height at least `1/2`, and modular
  images of the minor arc `y ≤ |x| ≤ 1/2` have height at most `1/(2y)`.
* `coefficient_eq_integral`: the coefficient as an integral over a horizontal segment.
* `coefficient_succ_eq_of_sub_const`: functions that differ by a constant have the same coefficients
  of `qⁿ`, `n ≥ 1`.
* `coefficient_sub_saddle_le`: both arcs; the error is `O(exp (3 S / 4))`.
* `exists_coefficient_expansion`, `tendsto_coefficient_div`, `tendsto_log_coefficient`: the
  two-term expansion, the ratio, and the logarithm with its term `-(3/2) log S`.

The condition `4 ≤ n` in the estimates says that the height `1/√n` is at most `1/2`.

## Scope

The hypotheses describe one function up to a constant, and not a family. A holomorphic function on
the upper half plane that is invariant under `SL₂(ℤ)` and has the expansion `q⁻¹ + O(1)` at the cusp
is `j` plus a constant, and a constant changes `b(1)` only. This remark is not proved here; the
theorems use the hypotheses as stated. Negative weight is treated in `SKEFTHawking.WeightedContour`.

The result is classical and no novelty is claimed. Exact convergent series for the coefficients of
`j` are due to H. Petersson, "Über die Entwicklungskoeffizienten der automorphen Formen", Acta
Mathematica (1932), and H. Rademacher, "The Fourier coefficients of the modular invariant J(τ)",
American Journal of Mathematics (1938); both are cited from memory and not checked against the
source. The argument here has one saddle and keeps the first term of that series. The exponent
`-3/2` comes from weight zero: one power of `S` is the height of the contour and one half is the
width of the saddle. The theorems are about coefficients of a function on the upper half plane, and
say nothing about the entropy of a black hole. The constant in the remainder depends on `b` and is
not made explicit.

The hypotheses are satisfied by the character of every positive-definite even unimodular form of
rank 24, see `SKEFTHawking.CharacterAsymptotics`.
-/

noncomputable section

namespace SKEFTHawking.PolarContour

open Complex MeasureTheory Filter UpperHalfPlane
open scoped Real Topology MatrixGroups

local notation "𝕢" => Function.Periodic.qParam

/-! ## The saddle integral -/

/-- The integral over the major arc after removal of the factor `exp S`. -/
def saddleIntegral (S : ℝ) : ℂ :=
  ∫ u in (-1 : ℝ)..1, cexp (-(S / 2) * u ^ 2 / (1 - u * I))

/-- The even part of the polynomial in the expansion of the saddle integrand. -/
def evenPart (S u : ℝ) : ℝ := 1 + S * u ^ 4 / 2 - S ^ 2 * u ^ 6 / 8

/-- The odd part of the polynomial in the expansion of the saddle integrand. -/
def oddPart (S u : ℝ) : ℝ :=
  -(S / 2) * (u ^ 3 - u ^ 5) - S ^ 2 * u ^ 7 / 4 + S ^ 3 * u ^ 9 / 48

private theorem pow_le_exp_sixteenth {p : ℝ} (hp : 0 ≤ p) (k : ℕ) :
    p ^ k ≤ k.factorial * 16 ^ k * rexp (p / 16) := by
  have h := Real.pow_div_factorial_le_exp (x := p / 16) (by positivity) k
  rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h
  linarith

/-- The inverse of `1 - iu` and two bounds on its absolute value. -/
theorem inv_facts (u : ℝ) : ∃ w : ℂ, w * (1 - u * I) = 1 ∧ ‖w‖ ≤ 1 ∧
    (|u| ≤ 1 → |u| * ‖w‖ ≤ 3 / 4) := by
  have hsq : ‖(1 - u * I : ℂ)‖ ^ 2 = 1 + u ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have hne : (1 - u * I : ℂ) ≠ 0 := fun h => by
    rw [h] at hsq
    simp at hsq
    nlinarith
  have hw : ‖(1 - u * I : ℂ)⁻¹‖ ^ 2 * (1 + u ^ 2) = 1 := by
    rw [← hsq, ← mul_pow, ← norm_mul, inv_mul_cancel₀ hne]
    simp
  refine ⟨(1 - u * I)⁻¹, inv_mul_cancel₀ hne, ?_, fun hu => ?_⟩
  · nlinarith [norm_nonneg (1 - u * I : ℂ)⁻¹, sq_nonneg (u * ‖(1 - u * I : ℂ)⁻¹‖)]
  · refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    have h1 : u ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one u).2 hu
    rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg ‖(1 - u * I : ℂ)⁻¹‖]

/-- The expansion of `exp z` for `z = (S / 2) j³ w` with `w = (1 - j)⁻¹`. -/
private theorem norm_exp_sub_poly_le {S : ℝ} (hS : 0 < S) {j w : ℂ} (hw : w * (1 - j) = 1)
    (hw1 : ‖w‖ ≤ 1) (hj : ‖j‖ ≤ 1) :
    ‖cexp (S / 2 * j ^ 3 * w) - (1 + S / 2 * (j ^ 3 + j ^ 4 + j ^ 5) +
      S ^ 2 / 8 * (j ^ 6 * (1 + 2 * j)) + S ^ 3 / 48 * j ^ 9)‖ ≤
      (S / 2 * ‖j‖ ^ 3) ^ 4 * rexp ‖S / 2 * j ^ 3 * w‖ + S / 2 * ‖j‖ ^ 6 +
        S ^ 2 / 8 * (‖j‖ ^ 8 * 5) + S ^ 3 / 48 * (‖j‖ ^ 10 * 7) := by
  have hT := Complex.norm_exp_sub_sum_le_norm_mul_exp (S / 2 * j ^ 3 * w) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hT
  have hS' : ‖(S : ℂ)‖ = S := by rw [Complex.norm_real, Real.norm_of_nonneg hS.le]
  have hw2 : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hw1
  have hw3 : ‖w‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) hw1
  have hz : ‖(S / 2 * j ^ 3 * w : ℂ)‖ ≤ S / 2 * ‖j‖ ^ 3 := by
    simp only [norm_mul, norm_div, norm_pow, hS', Complex.norm_ofNat]
    exact mul_le_of_le_one_right (by positivity) hw1
  have n1 : ‖(S / 2 * (j ^ 6 * w) : ℂ)‖ ≤ S / 2 * ‖j‖ ^ 6 := by
    simp only [norm_mul, norm_div, norm_pow, hS', Complex.norm_ofNat]
    gcongr
    exact mul_le_of_le_one_right (by positivity) hw1
  have p2 : ‖3 - 2 * j‖ ≤ 5 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_ofNat]
    linarith
  have p3 : ‖3 - 3 * j + j ^ 2‖ ≤ 7 := by
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le (3 : ℂ) (3 * j)
    rw [norm_mul, Complex.norm_ofNat] at this
    rw [norm_pow]
    nlinarith [norm_nonneg j]
  have n2 : ‖(S ^ 2 / 8 * (j ^ 8 * (w ^ 2 * (3 - 2 * j))) : ℂ)‖ ≤ S ^ 2 / 8 * (‖j‖ ^ 8 * 5) := by
    rw [norm_mul, norm_mul (j ^ 8), norm_mul (w ^ 2)]
    simp only [norm_div, norm_pow, hS', Complex.norm_ofNat]
    gcongr
    exact (mul_le_of_le_one_left (norm_nonneg _) hw2).trans p2
  have n3 : ‖(S ^ 3 / 48 * (j ^ 10 * (w ^ 3 * (3 - 3 * j + j ^ 2))) : ℂ)‖ ≤
      S ^ 3 / 48 * (‖j‖ ^ 10 * 7) := by
    rw [norm_mul, norm_mul (j ^ 10), norm_mul (w ^ 3)]
    simp only [norm_div, norm_pow, hS', Complex.norm_ofNat]
    gcongr
    exact (mul_le_of_le_one_left (norm_nonneg _) hw3).trans p3
  have n0 : ‖(S / 2 * j ^ 3 * w : ℂ)‖ ^ 4 * rexp ‖(S / 2 * j ^ 3 * w : ℂ)‖ ≤
      (S / 2 * ‖j‖ ^ 3) ^ 4 * rexp ‖(S / 2 * j ^ 3 * w : ℂ)‖ := by gcongr
  refine (le_of_eq (congrArg norm ?_)).trans (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le_of_le (hT.trans n0) n1) n2) n3)
  push_cast
  linear_combination (-(S / 2 * j ^ 3 * (1 + j + j ^ 2)) -
    S ^ 2 / 8 * j ^ 6 * (1 + 2 * j) * (w * (1 - j) + 1) -
    S ^ 3 / 48 * j ^ 9 * ((w * (1 - j)) ^ 2 + w * (1 - j) + 1)) * -hw

/-- **The integrand near the saddle.** On `[-1, 1]` the integrand agrees with a Gaussian times an
explicit polynomial, up to `S⁻²` times a wider Gaussian. -/
theorem norm_saddle_sub_le {S u : ℝ} (hS : 0 < S) (hu : |u| ≤ 1) :
    ‖cexp (-(S / 2) * u ^ 2 / (1 - u * I)) -
      rexp (-(S / 2) * u ^ 2) * (evenPart S u + oddPart S u * I)‖ ≤
      8 * 10 ^ 8 / S ^ 2 * rexp (-(S / 16) * u ^ 2) := by
  obtain ⟨w, hw, hw1, hw2⟩ := inv_facts u
  specialize hw2 hu
  obtain ⟨j, hj⟩ : ∃ j : ℂ, j = u * I := ⟨_, rfl⟩
  rw [← hj] at hw ⊢
  have hjn : ‖j‖ = |u| := by rw [hj]; simp
  have ht0 : 0 ≤ |u| := abs_nonneg u
  have hS' : ‖(S : ℂ)‖ = S := by rw [Complex.norm_real, Real.norm_of_nonneg hS.le]
  have hu2 : (u : ℂ) ^ 2 = -j ^ 2 := by rw [hj, mul_pow, I_sq]; ring
  have hne : (1 - j : ℂ) ≠ 0 := right_ne_zero_of_mul_eq_one hw
  have harg : (-(S / 2) * u ^ 2 / (1 - j) : ℂ) =
      ((-(S / 2) * u ^ 2 : ℝ) : ℂ) + S / 2 * j ^ 3 * w := by
    rw [div_eq_iff hne]
    push_cast
    rw [hu2]
    linear_combination (-(S / 2 * j ^ 3) : ℂ) * hw
  have hP : (evenPart S u + oddPart S u * I : ℂ) = 1 + S / 2 * (j ^ 3 + j ^ 4 + j ^ 5) +
      S ^ 2 / 8 * (j ^ 6 * (1 + 2 * j)) + S ^ 3 / 48 * j ^ 9 := by
    have h3 : I ^ 3 = -I := I_pow_three
    have h4 : I ^ 4 = 1 := I_pow_four
    have h5 : I ^ 5 = I := by rw [pow_succ, h4, one_mul]
    have h6 : I ^ 6 = -1 := by rw [show 6 = 4 + 2 from rfl, pow_add, h4, I_sq, one_mul]
    have h7 : I ^ 7 = -I := by rw [show 7 = 4 + 3 from rfl, pow_add, h4, h3, one_mul]
    have h9 : I ^ 9 = I := by rw [show 9 = 4 + 5 from rfl, pow_add, h4, h5, one_mul]
    rw [hj, evenPart, oddPart]
    push_cast
    simp only [mul_add, mul_pow, h3, h4, h5, h6, h9]
    linear_combination (-(S ^ 2 * u ^ 7 / 4) : ℂ) * h7 + (S ^ 2 * u ^ 7 / 4 : ℂ) * I * h6
  rw [harg, hP, Complex.exp_add, ← Complex.ofReal_exp, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hmain := norm_exp_sub_poly_le hS hw hw1 (hjn.trans_le hu)
  rw [hjn] at hmain
  have hz : ‖(S / 2 * j ^ 3 * w : ℂ)‖ ≤ 3 / 8 * (S * |u| ^ 2) := by
    simp only [norm_mul, norm_div, norm_pow, hS', Complex.norm_ofNat, hjn]
    nlinarith [mul_le_mul_of_nonneg_left hw2 (show 0 ≤ S / 2 * |u| ^ 2 by positivity)]
  set p := S * |u| ^ 2 with hp
  have hp0 : 0 ≤ p := by positivity
  have a1 : -(S / 2) * u ^ 2 = -(p / 2) := by rw [hp, sq_abs]; ring
  have a2 : -(S / 16) * u ^ 2 = -(p / 16) := by rw [hp, sq_abs]; ring
  rw [a1, a2]
  have q : ∀ k : ℕ, rexp (-(p / 8)) * p ^ k ≤ k.factorial * 16 ^ k * rexp (-(p / 16)) := by
    intro k
    have h := mul_le_mul_of_nonneg_left (pow_le_exp_sixteenth hp0 k) (Real.exp_pos (-(p / 8))).le
    refine h.trans (le_of_eq ?_)
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  have E1 : rexp (-(p / 2)) * rexp ‖(S / 2 * j ^ 3 * w : ℂ)‖ ≤ rexp (-(p / 8)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have E2 : rexp (-(p / 2)) ≤ rexp (-(p / 8)) := by
    rw [Real.exp_le_exp]
    linarith
  have q3 := q 3
  have q4 := q 4
  have q5 := q 5
  have q6 := q 6
  norm_num [Nat.factorial] at q3 q4 q5 q6
  calc rexp (-(p / 2)) * _
      ≤ rexp (-(p / 2)) * _ := mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le
    _ = ((rexp (-(p / 2)) * rexp ‖(S / 2 * j ^ 3 * w : ℂ)‖) * (p ^ 6 / 16) +
        rexp (-(p / 2)) * (p ^ 3 / 2 + 5 * p ^ 4 / 8 + 7 * p ^ 5 / 48)) / S ^ 2 := by
      rw [hp]
      field_simp
      ring
    _ ≤ (rexp (-(p / 8)) * (p ^ 6 / 16) +
        rexp (-(p / 8)) * (p ^ 3 / 2 + 5 * p ^ 4 / 8 + 7 * p ^ 5 / 48)) / S ^ 2 := by gcongr
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      gcongr
      nlinarith [Real.exp_pos (-(p / 16))]

/-- The mass of a Gaussian outside `[-1, 1]`. -/
theorem gaussian_tail {S : ℝ} (hS : 0 < S) :
    |(∫ u in (-1 : ℝ)..1, rexp (-(S / 2) * u ^ 2)) - √(2 * π / S)| ≤
      32 / S ^ 2 * √(π / (S / 4)) := by
  have hi := integrable_exp_neg_mul_sq (half_pos hS)
  have hi4 := (integrable_exp_neg_mul_sq (show 0 < S / 4 by positivity)).const_mul (32 / S ^ 2)
  have h1 := integral_gaussian (S / 2)
  rw [show π / (S / 2) = 2 * π / S by field_simp] at h1
  have h2 := integral_add_compl (s := Set.Ioc (-1 : ℝ) 1) measurableSet_Ioc hi
  rw [intervalIntegral.integral_of_le (by norm_num), ← h1, ← h2, sub_add_cancel_left, abs_neg]
  have h3 : ∀ u ∈ (Set.Ioc (-1 : ℝ) 1)ᶜ, ‖rexp (-(S / 2) * u ^ 2)‖ ≤
      32 / S ^ 2 * rexp (-(S / 4) * u ^ 2) := fun u hu => by
    have hu1 : 1 ≤ u ^ 2 := by
      by_contra hlt
      have := abs_lt.1 ((sq_lt_one_iff_abs_lt_one u).1 (not_le.1 hlt))
      exact hu ⟨this.1, this.2.le⟩
    have h := Real.pow_div_factorial_le_exp (x := S * u ^ 2 / 4) (by positivity) 2
    have h4 : S ^ 2 ≤ (S * u ^ 2) ^ 2 := by
      gcongr
      exact le_mul_of_one_le_right hS.le hu1
    have h5 : 1 ≤ 32 / S ^ 2 * rexp (S * u ^ 2 / 4) := by
      rw [div_mul_eq_mul_div, one_le_div (by positivity)]
      norm_num [Nat.factorial] at h
      nlinarith
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    calc rexp (-(S / 2) * u ^ 2) ≤ rexp (-(S / 2) * u ^ 2) * (32 / S ^ 2 * rexp (S * u ^ 2 / 4)) :=
          le_mul_of_one_le_right (Real.exp_pos _).le h5
      _ = 32 / S ^ 2 * (rexp (-(S / 2) * u ^ 2) * rexp (S * u ^ 2 / 4)) := by ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi4.integrableOn
    ((ae_restrict_mem measurableSet_Ioc.compl).mono h3)).trans ?_
  refine (setIntegral_le_integral hi4 (Eventually.of_forall fun u => by positivity)).trans ?_
  rw [integral_const_mul, integral_gaussian]

/-- The Gaussian integral of the expansion: the moments of order 4 and 6 give `-3 / (8 S)`, by one
integration by parts, up to a boundary term. -/
private theorem integral_expansion {S : ℝ} (hS : 0 < S) :
    ∫ u in (-1 : ℝ)..1, (rexp (-(S / 2) * u ^ 2) * (evenPart S u + oddPart S u * I) : ℂ) =
      (((1 - 3 / (8 * S)) * (∫ u in (-1 : ℝ)..1, rexp (-(S / 2) * u ^ 2)) +
        2 * (3 / (8 * S) + 1 / 8 + S / 8) * rexp (-(S / 2)) : ℝ) : ℂ) := by
  have hodd : ∫ u in (-1 : ℝ)..1, rexp (-(S / 2) * u ^ 2) * oddPart S u = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1)
      (fun u : ℝ => rexp (-(S / 2) * u ^ 2) * oddPart S u)
    have h2 : ∀ u : ℝ, rexp (-(S / 2) * (-u) ^ 2) * oddPart S (-u) =
        -(rexp (-(S / 2) * u ^ 2) * oddPart S u) := fun u => by
      rw [neg_sq, oddPart, oddPart]
      ring
    simp only [h2, intervalIntegral.integral_neg, neg_neg] at h
    linarith
  have hd : ∀ u : ℝ, HasDerivAt
      (fun u => (3 / (8 * S) * u + u ^ 3 / 8 + S * u ^ 5 / 8) * rexp (-(S / 2) * u ^ 2))
      (rexp (-(S / 2) * u ^ 2) * evenPart S u - (1 - 3 / (8 * S)) * rexp (-(S / 2) * u ^ 2)) u := by
    intro u
    have e1 : HasDerivAt (fun u : ℝ => -(S / 2) * u ^ 2) (-(S / 2) * (2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).const_mul (-(S / 2))
    have e2 : HasDerivAt (fun u : ℝ => 3 / (8 * S) * u + u ^ 3 / 8 + S * u ^ 5 / 8)
        (3 / (8 * S) + 3 * u ^ 2 / 8 + S * (5 * u ^ 4) / 8) u := by
      have h := (((hasDerivAt_id u).const_mul (3 / (8 * S))).add
        ((hasDerivAt_pow 3 u).div_const 8)).add (((hasDerivAt_pow 5 u).const_mul S).div_const 8)
      exact h.congr_deriv (by norm_num)
    refine (e2.mul e1.exp).congr_deriv ?_
    rw [evenPart]
    field_simp
    ring
  have c1 : Continuous fun u : ℝ => rexp (-(S / 2) * u ^ 2) := by fun_prop
  have c2 : Continuous fun u : ℝ => rexp (-(S / 2) * u ^ 2) * evenPart S u := by
    unfold evenPart
    fun_prop
  have c3 : Continuous fun u : ℝ => rexp (-(S / 2) * u ^ 2) * oddPart S u := by
    unfold oddPart
    fun_prop
  have heven := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
    (fun u _ => hd u) ((c2.sub (c1.const_mul _)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (c2.intervalIntegrable _ _)
    ((c1.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul] at heven
  have hsplit : ∀ u : ℝ, (rexp (-(S / 2) * u ^ 2) * (evenPart S u + oddPart S u * I) : ℂ) =
      ((rexp (-(S / 2) * u ^ 2) * evenPart S u : ℝ) : ℂ) +
        ((rexp (-(S / 2) * u ^ 2) * oddPart S u : ℝ) : ℂ) * I := fun u => by
    push_cast
    ring
  have d2 : Continuous fun u : ℝ => ((rexp (-(S / 2) * u ^ 2) * evenPart S u : ℝ) : ℂ) :=
    continuous_ofReal.comp c2
  have d3 : Continuous fun u : ℝ => ((rexp (-(S / 2) * u ^ 2) * oddPart S u : ℝ) : ℂ) * I :=
    (continuous_ofReal.comp c3).mul continuous_const
  simp only [hsplit]
  rw [intervalIntegral.integral_add (d2.intervalIntegrable _ _) (d3.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hodd, ofReal_zero, zero_mul, add_zero, ofReal_inj,
    eq_add_of_sub_eq heven]
  norm_num
  ring

/-- Two integrals over `[-1, 1]` differ by at most a Gaussian integral that dominates the difference
of the integrands. -/
theorem norm_integral_sub_le {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c)
    (h : ∀ u : ℝ, |u| ≤ 1 → ‖f u - g u‖ ≤ K * rexp (-c * u ^ 2)) :
    ‖(∫ u in (-1 : ℝ)..1, f u) - ∫ u in (-1 : ℝ)..1, g u‖ ≤ K * √(π / c) := by
  have hi := (integrable_exp_neg_mul_sq hc).const_mul K
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_of_le (by norm_num)]
  refine (norm_integral_le_of_norm_le hi.integrableOn
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => h u (abs_le.2 ⟨hu.1.le, hu.2⟩))).trans ?_
  refine (setIntegral_le_integral hi
    (Eventually.of_forall fun u => mul_nonneg hK (Real.exp_pos _).le)).trans ?_
  rw [integral_const_mul, integral_gaussian]

/-- The saddle integrand is continuous. -/
theorem continuous_saddle (S : ℝ) :
    Continuous fun u : ℝ => cexp (-(S / 2) * u ^ 2 / (1 - u * I)) := by
  have hden : ∀ u : ℝ, (1 - u * I : ℂ) ≠ 0 := fun u => by
    obtain ⟨w, hw, -⟩ := inv_facts u
    exact right_ne_zero_of_mul_eq_one hw
  have h1 : Continuous fun u : ℝ => (-(S / 2) * u ^ 2 : ℂ) := by fun_prop
  have h2 : Continuous fun u : ℝ => (1 - u * I : ℂ) := by fun_prop
  exact (h1.div h2 hden).cexp

private theorem continuous_expansion (S : ℝ) : Continuous fun u : ℝ =>
    (rexp (-(S / 2) * u ^ 2) * (evenPart S u + oddPart S u * I) : ℂ) := by
  unfold evenPart oddPart
  fun_prop

private theorem saddle_sub_expansion {S : ℝ} (hS0 : 0 < S) :
    ‖saddleIntegral S - ∫ u in (-1 : ℝ)..1,
      (rexp (-(S / 2) * u ^ 2) * (evenPart S u + oddPart S u * I) : ℂ)‖ ≤
      8 * 10 ^ 8 / S ^ 2 * √(π / (S / 16)) := by
  have c1 := continuous_saddle S
  have c2 := continuous_expansion S
  have h := fun (u : ℝ) (hu : |u| ≤ 1) => norm_saddle_sub_le hS0 hu
  have hK : (0 : ℝ) ≤ 8 * 10 ^ 8 / S ^ 2 := by positivity
  generalize (8 * 10 ^ 8 / S ^ 2 : ℝ) = K at h hK ⊢
  rw [saddleIntegral]
  exact norm_integral_sub_le c1 c2 hK (by positivity) h

/-- Comparison of Gaussian widths with `√(2π / S)`. -/
theorem sqrt_bounds {S : ℝ} (hS : 1 ≤ S) :
    √(π / (S / 16)) ≤ 3 * √(2 * π / S) ∧ √(π / (S / 4)) ≤ 2 * √(2 * π / S) ∧
      1 / S ≤ √(2 * π / S) := by
  have hS0 : 0 < S := one_pos.trans_le hS
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity),
      div_div_eq_mul_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hS0.le
  · rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity),
      div_div_eq_mul_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hS0.le
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hS0]
    nlinarith [Real.pi_gt_three]

private theorem boundary_le {S : ℝ} (hS : 1 ≤ S) :
    2 * (3 / (8 * S) + 1 / 8 + S / 8) * rexp (-(S / 2)) ≤ 768 / S ^ 2 * √(2 * π / S) := by
  have hS0 : 0 < S := one_pos.trans_le hS
  have hr1 := (sqrt_bounds hS).2.2
  have h := Real.pow_div_factorial_le_exp (x := S / 2) (by positivity) 4
  norm_num [Nat.factorial] at h
  have h3 : 3 / (8 * S) + 1 / 8 + S / 8 ≤ S := by
    have : 3 / (8 * S) ≤ 3 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have h4 : S * rexp (-(S / 2)) ≤ 384 / S ^ 3 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith
  calc 2 * (3 / (8 * S) + 1 / 8 + S / 8) * rexp (-(S / 2))
      ≤ 2 * S * rexp (-(S / 2)) := by gcongr
    _ ≤ 768 / S ^ 2 * (1 / S) := by
      rw [div_mul_div_comm, ← pow_succ, mul_assoc]
      refine (mul_le_mul_of_nonneg_left h4 two_pos.le).trans (le_of_eq ?_)
      ring
    _ ≤ _ := by gcongr

/-- **The saddle integral.** For `S ≥ 1`,
`I(S) = √(2π / S) (1 - 3 / (8 S) + O(S⁻²))`, with an explicit constant in the remainder. -/
theorem norm_saddleIntegral_sub_le {S : ℝ} (hS : 1 ≤ S) :
    ‖saddleIntegral S - (√(2 * π / S) * (1 - 3 / (8 * S)) : ℝ)‖ ≤
      25 * 10 ^ 8 / S ^ 2 * √(2 * π / S) := by
  have hS0 : 0 < S := one_pos.trans_le hS
  have h1 := saddle_sub_expansion hS0
  rw [integral_expansion hS0] at h1
  have h2 := gaussian_tail hS0
  have hb := boundary_le hS
  obtain ⟨s16, s4, -⟩ := sqrt_bounds hS
  have hr0 : 0 ≤ √(2 * π / S) := Real.sqrt_nonneg _
  generalize √(2 * π / S) = r at *
  generalize (∫ u in (-1 : ℝ)..1, rexp (-(S / 2) * u ^ 2)) = M at *
  have hc : |1 - 3 / (8 * S)| ≤ 1 := by
    have : 3 / (8 * S) ≤ 3 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h0 : 0 < 3 / (8 * S) := by positivity
    rw [abs_le]
    constructor <;> linarith
  have h3 : ‖(((1 - 3 / (8 * S)) * M + 2 * (3 / (8 * S) + 1 / 8 + S / 8) * rexp (-(S / 2)) : ℝ) : ℂ)
      - (r * (1 - 3 / (8 * S)) : ℝ)‖ ≤ 32 / S ^ 2 * (2 * r) + 768 / S ^ 2 * r := by
    rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [show (1 - 3 / (8 * S)) * M + 2 * (3 / (8 * S) + 1 / 8 + S / 8) * rexp (-(S / 2)) -
      r * (1 - 3 / (8 * S)) = (1 - 3 / (8 * S)) * (M - r) +
        2 * (3 / (8 * S) + 1 / 8 + S / 8) * rexp (-(S / 2)) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (h2.trans (by gcongr))
    · rwa [abs_of_nonneg (by positivity)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h3).trans ?_)
  calc 8 * 10 ^ 8 / S ^ 2 * √(π / (S / 16)) + (32 / S ^ 2 * (2 * r) + 768 / S ^ 2 * r)
      ≤ 8 * 10 ^ 8 / S ^ 2 * (3 * r) + (32 / S ^ 2 * (2 * r) + 768 / S ^ 2 * r) := by gcongr
    _ = (24 * 10 ^ 8 + 832) / S ^ 2 * r := by ring
    _ ≤ _ := by gcongr; norm_num

/-! ## The character on the upper half plane -/

section Arcs

variable {b : ℕ → ℝ} {J : ℍ → ℂ}

/-- A function with an expansion `q⁻¹ ∑ₖ b(k) qᵏ` that is invariant under `τ ↦ -1/τ` is invariant
under `SL₂(ℤ)`. -/
theorem smul_eq_of_expansion
    (hJ : ∀ τ : ℍ, HasSum (fun k => (b k : ℂ) * 𝕢 1 τ ^ k) (𝕢 1 τ * J τ))
    (hS : ∀ τ : ℍ, J (ModularGroup.S • τ) = J τ) (γ : SL(2, ℤ)) (τ : ℍ) : J (γ • τ) = J τ := by
  have hT : ∀ τ : ℍ, J (ModularGroup.T • τ) = J τ := fun τ => by
    have hq : 𝕢 1 ((ModularGroup.T • τ : ℍ) : ℂ) = 𝕢 1 (τ : ℂ) := by
      rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, add_comm]
      simp [Function.Periodic.qParam, mul_add, Complex.exp_add]
    have h := hJ (ModularGroup.T • τ)
    rw [hq] at h
    exact mul_left_cancel₀ (Function.Periodic.qParam_ne_zero _) (h.unique (hJ τ))
  have hγ : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  induction hγ using Subgroup.closure_induction generalizing τ with
  | one => rw [one_smul]
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact hS τ
    · exact hT τ
  | mul x y _ _ hx hy => rw [mul_smul, hx, hy]
  | inv x _ hx => rw [← hx, smul_inv_smul]

/-- The two bounds at height at least `1/2`: the polar term is the whole unbounded part. -/
theorem exists_regular_bounds (h0 : b 0 = 1)
    (hJ : ∀ τ : ℍ, HasSum (fun k => (b k : ℂ) * 𝕢 1 τ ^ k) (𝕢 1 τ * J τ)) :
    ∃ C, 0 ≤ C ∧ ∀ τ : ℍ, 1 / 2 ≤ τ.im → ‖J τ - (𝕢 1 τ)⁻¹‖ ≤ C ∧
      ‖J τ‖ ≤ (1 + C) * rexp (2 * π * τ.im) := by
  let τ₀ : ℍ := ⟨(1 / 2 : ℝ) * I, by simp⟩
  have hn : ∀ τ : ℍ, ‖𝕢 1 (τ : ℂ)‖ = rexp (-(2 * π * τ.im)) := fun τ => by
    rw [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im]
    ring_nf
  have hqne : ∀ τ : ℍ, 𝕢 1 (τ : ℂ) ≠ 0 := fun τ => Function.Periodic.qParam_ne_zero _
  have hs0 : Summable fun k => |b (k + 1)| * ‖𝕢 1 (τ₀ : ℂ)‖ ^ k := by
    have h1 := (summable_nat_add_iff 1).2 (hJ τ₀).summable.norm
    refine (h1.mul_right ‖𝕢 1 (τ₀ : ℂ)‖⁻¹).congr fun k => ?_
    have := norm_ne_zero_iff.2 (hqne τ₀)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_succ]
    field_simp
  refine ⟨∑' k, |b (k + 1)| * ‖𝕢 1 (τ₀ : ℂ)‖ ^ k,
    tsum_nonneg fun k => by positivity, fun τ hτ => ?_⟩
  set C := ∑' k, |b (k + 1)| * ‖𝕢 1 (τ₀ : ℂ)‖ ^ k
  have hle : ‖𝕢 1 (τ : ℂ)‖ ≤ ‖𝕢 1 (τ₀ : ℂ)‖ := by
    have h0 : τ₀.im = 1 / 2 := by
      change ((1 / 2 : ℝ) * I : ℂ).im = _
      simp
    rw [hn, hn, h0, Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  have h1 := (hasSum_nat_add_iff' 1).2 (hJ τ)
  simp only [Finset.sum_range_one, h0, ofReal_one, pow_zero, mul_one] at h1
  have h2 : HasSum (fun k => (b (k + 1) : ℂ) * 𝕢 1 (τ : ℂ) ^ k) (J τ - (𝕢 1 τ)⁻¹) := by
    have h := h1.mul_left (𝕢 1 (τ : ℂ))⁻¹
    rw [mul_sub, inv_mul_cancel_left₀ (hqne τ), mul_one] at h
    refine h.congr_fun fun k => ?_
    have := hqne τ
    rw [pow_succ]
    field_simp
  have h3 : ‖J τ - (𝕢 1 τ)⁻¹‖ ≤ C := by
    rw [← h2.tsum_eq]
    refine tsum_of_norm_bounded hs0.hasSum fun k => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle k) (abs_nonneg _)
  refine ⟨h3, ?_⟩
  have h4 : ‖(𝕢 1 (τ : ℂ))⁻¹‖ = rexp (2 * π * τ.im) := by
    rw [norm_inv, hn, ← Real.exp_neg, neg_neg]
  have h5 : 1 ≤ rexp (2 * π * τ.im) :=
    Real.one_le_exp (mul_nonneg Real.two_pi_pos.le τ.im_pos.le)
  have h6 := norm_le_norm_add_norm_sub' (J τ) (𝕢 1 (τ : ℂ))⁻¹
  rw [h4] at h6
  have hC := (norm_nonneg _).trans h3
  nlinarith

/-- **Heights on the minor arc.** If `y ≤ |x| ≤ 1/2`, no point of the modular orbit of `x + iy`
is higher than `1 / (2y)`. -/
theorem im_smul_le {τ : ℍ} (h1 : τ.im ≤ |τ.re|) (h2 : |τ.re| ≤ 1 / 2) (γ : SL(2, ℤ)) :
    (γ • τ).im ≤ 1 / (2 * τ.im) := by
  have hy := τ.im_pos
  have hx2 : τ.im ^ 2 ≤ τ.re ^ 2 := by
    rw [← sq_abs τ.re]
    gcongr
  have hx4 : τ.re ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs τ.re]
    nlinarith [abs_nonneg τ.re]
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact γ.det_coe
  have hd : Complex.normSq (UpperHalfPlane.denom γ τ) =
      ((γ 1 0 : ℝ) * τ.re + γ 1 1) ^ 2 + (γ 1 0 : ℝ) ^ 2 * τ.im ^ 2 := by
    rw [ModularGroup.denom_apply, Complex.normSq_apply]
    simp
    ring
  have key : 2 * τ.im ^ 2 ≤ ((γ 1 0 : ℝ) * τ.re + γ 1 1) ^ 2 + (γ 1 0 : ℝ) ^ 2 * τ.im ^ 2 := by
    generalize γ 1 0 = c at *
    generalize γ 1 1 = d at *
    rcases lt_or_ge 1 |c| with hc | hc
    · have : 4 ≤ c ^ 2 := by
        rw [← sq_abs]
        nlinarith
      have : (4 : ℝ) ≤ (c : ℝ) ^ 2 := by exact_mod_cast this
      nlinarith [sq_nonneg ((c : ℝ) * τ.re + d), sq_nonneg τ.im]
    · have hd2 : d ^ 2 ≥ |d| := by
        rw [← sq_abs]
        rcases (abs_nonneg d).eq_or_lt with h | h
        · simp [← h]
        · nlinarith
      have hxb := abs_le.1 h2
      obtain ⟨hc1, hc2⟩ := abs_le.1 hc
      have hdR : (|d| : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hd2
      have hdx : |(d : ℝ) * τ.re| ≤ |(d : ℝ)| * (1 / 2) := by
        rw [abs_mul]
        gcongr
      have hdx' := abs_le.1 hdx
      interval_cases c
      · push_cast
        nlinarith
      · have hd0 : d ≠ 0 := by
          rintro rfl
          simp at hdet
        have : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd0
        push_cast
        nlinarith
      · push_cast
        nlinarith
  rw [ModularGroup.im_smul_eq_div_normSq, hd, div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith

/-- The point `x + iy` of the upper half plane. -/
def point {y : ℝ} (hy : 0 < y) (x : ℝ) : ℍ := ⟨x + y * I, by simpa using hy⟩

/-- The real part of `x + iy`. -/
theorem point_re {y : ℝ} (hy : 0 < y) (x : ℝ) : (point hy x).re = x := by
  change (x + y * I : ℂ).re = x
  simp

/-- The imaginary part of `x + iy`. -/
theorem point_im {y : ℝ} (hy : 0 < y) (x : ℝ) : (point hy x).im = y := by
  change (x + y * I : ℂ).im = y
  simp

/-- The absolute value of `q` at `x + iy` is `exp (-2πy)`. -/
theorem norm_q_point {y : ℝ} (hy : 0 < y) (x : ℝ) :
    ‖𝕢 1 (point hy x : ℂ)‖ = rexp (-(2 * π * y)) := by
  rw [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im, point_im]
  ring_nf

private theorem continuous_q_point {y : ℝ} (hy : 0 < y) :
    Continuous fun x : ℝ => 𝕢 1 (point hy x : ℂ) := by
  change Continuous fun x : ℝ => cexp (2 * π * I * (x + y * I) / (1 : ℝ))
  fun_prop

/-- Orthogonality of the powers of `q` on a horizontal segment of length one. -/
private theorem integral_q_pow {y : ℝ} (hy : 0 < y) (k m : ℕ) :
    ∫ x in (-(1 / 2) : ℝ)..(1 / 2),
      𝕢 1 (point hy x : ℂ) ^ k * (𝕢 1 (point hy x : ℂ) ^ m)⁻¹ = if k = m then 1 else 0 := by
  split_ifs with h
  · subst h
    have : ∀ x : ℝ, 𝕢 1 (point hy x : ℂ) ^ k * (𝕢 1 (point hy x : ℂ) ^ k)⁻¹ = 1 := fun x =>
      mul_inv_cancel₀ (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _))
    simp only [this, intervalIntegral.integral_const]
    norm_num
  · set c : ℂ := 2 * π * I * ((k : ℂ) - m) with hc
    have hkm : ((k : ℂ) - m) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h)
    have hc0 : c ≠ 0 := mul_ne_zero Complex.two_pi_I_ne_zero hkm
    have h1 : ∀ x : ℝ, 𝕢 1 (point hy x : ℂ) ^ k * (𝕢 1 (point hy x : ℂ) ^ m)⁻¹ =
        cexp (c * (y * I)) * cexp (c * x) := fun x => by
      change cexp (2 * π * I * (x + y * I) / (1 : ℝ)) ^ k *
        (cexp (2 * π * I * (x + y * I) / (1 : ℝ)) ^ m)⁻¹ = _
      rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_neg,
        ← Complex.exp_add, ← Complex.exp_add, hc]
      congr 1
      push_cast
      ring
    simp only [h1]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc0]
    have h2 : cexp (c * ((1 / 2 : ℝ) : ℂ)) = cexp (c * ((-(1 / 2) : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨(k : ℤ) - m, ?_⟩
      rw [hc]
      push_cast
      ring
    rw [h2, sub_self, zero_div, mul_zero]

/-- **The coefficient formula.** The coefficient of `qⁿ` in `J` is the integral of `J q⁻ⁿ` over a
horizontal segment of length one, at any height; the integrand is continuous. -/
theorem coefficient_eq_integral
    (hJ : ∀ τ : ℍ, HasSum (fun k => (b k : ℂ) * 𝕢 1 τ ^ k) (𝕢 1 τ * J τ))
    {y : ℝ} (hy : 0 < y) (n : ℕ) :
    (Continuous fun x : ℝ => J (point hy x) * (𝕢 1 (point hy x : ℂ) ^ n)⁻¹) ∧
      ∫ x in (-(1 / 2) : ℝ)..(1 / 2), J (point hy x) * (𝕢 1 (point hy x : ℂ) ^ n)⁻¹ =
        b (n + 1) := by
  set R := rexp (-(2 * π * y)) with hR
  have hne : ∀ x : ℝ, 𝕢 1 (point hy x : ℂ) ≠ 0 := fun x => Function.Periodic.qParam_ne_zero _
  let F : ℕ → ℝ → ℂ := fun k x =>
    b k * (𝕢 1 (point hy x : ℂ) ^ k * (𝕢 1 (point hy x : ℂ) ^ (n + 1))⁻¹)
  have hcont : ∀ k, Continuous (F k) := fun k =>
    continuous_const.mul (((continuous_q_point hy).pow k).mul
      (((continuous_q_point hy).pow (n + 1)).inv₀ fun x => pow_ne_zero _ (hne x)))
  have hF : ∀ x, HasSum (fun k => F k x) (J (point hy x) * (𝕢 1 (point hy x : ℂ) ^ n)⁻¹) := by
    intro x
    have h := (hJ (point hy x)).mul_right (𝕢 1 (point hy x : ℂ) ^ (n + 1))⁻¹
    have e : 𝕢 1 (point hy x : ℂ) * J (point hy x) * (𝕢 1 (point hy x : ℂ) ^ (n + 1))⁻¹ =
        J (point hy x) * (𝕢 1 (point hy x : ℂ) ^ n)⁻¹ := by
      have := hne x
      rw [pow_succ]
      field_simp
    rw [e] at h
    exact h.congr_fun fun k => by simp only [F, mul_assoc]
  have hnorm : ∀ k x, ‖F k x‖ = |b k| * (R ^ k * (R ^ (n + 1))⁻¹) := fun k x => by
    simp only [F, norm_mul, norm_inv, norm_pow, norm_q_point, Complex.norm_real,
      Real.norm_eq_abs, ← hR]
  have hsum : Summable fun k => |b k| * (R ^ k * (R ^ (n + 1))⁻¹) :=
    (hF 0).summable.norm.congr fun k => hnorm k 0
  refine ⟨(continuous_tsum hcont hsum fun k x => (hnorm k x).le).congr fun x => (hF x).tsum_eq, ?_⟩
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := -(1 / 2)) (b := 1 / 2) (F := F) (fun k _ => |b k| * (R ^ k * (R ^ (n + 1))⁻¹))
    (fun k => (hcont k).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun x _ => (hnorm k x).le)
    (Eventually.of_forall fun x _ => hsum) intervalIntegrable_const
    (Eventually.of_forall fun x _ => hF x)
  have h2 : ∀ k, ∫ x in (-(1 / 2) : ℝ)..(1 / 2), F k x = if k = n + 1 then (b (n + 1) : ℂ) else 0 :=
    fun k => by
      simp only [F]
      rw [intervalIntegral.integral_const_mul, integral_q_pow]
      split_ifs with hk
      · rw [hk, mul_one]
      · rw [mul_zero]
  simp only [h2] at h
  exact h.unique (hasSum_ite_eq (n + 1) _)

/-- **Coefficients do not see a constant.** If two functions with expansions `q⁻¹ ∑ₖ b(k) qᵏ` and
`q⁻¹ ∑ₖ b'(k) qᵏ` differ by a constant, then `b'(n + 1) = b(n + 1)` for `n ≥ 1`. -/
theorem coefficient_succ_eq_of_sub_const {b' : ℕ → ℝ} {J' : ℍ → ℂ} {c : ℂ}
    (hJ : ∀ τ : ℍ, HasSum (fun k => (b k : ℂ) * 𝕢 1 τ ^ k) (𝕢 1 τ * J τ))
    (hJ' : ∀ τ : ℍ, HasSum (fun k => (b' k : ℂ) * 𝕢 1 τ ^ k) (𝕢 1 τ * J' τ))
    (hc : ∀ τ, J' τ = J τ + c) {n : ℕ} (hn : 1 ≤ n) : b' (n + 1) = b (n + 1) := by
  obtain ⟨hf, hi⟩ := coefficient_eq_integral hJ one_pos n
  obtain ⟨-, hi'⟩ := coefficient_eq_integral hJ' one_pos n
  have hq := integral_q_pow one_pos 0 n
  rw [ite_eq_right (by omega)] at hq
  have hcont : Continuous fun x : ℝ =>
      c * (𝕢 1 (point one_pos x : ℂ) ^ 0 * (𝕢 1 (point one_pos x : ℂ) ^ n)⁻¹) :=
    continuous_const.mul (((continuous_q_point one_pos).pow 0).mul
      (((continuous_q_point one_pos).pow n).inv₀ fun x =>
        pow_ne_zero _ (Function.Periodic.qParam_ne_zero _)))
  have h : ∀ x : ℝ, J' (point one_pos x) * (𝕢 1 (point one_pos x : ℂ) ^ n)⁻¹ =
      J (point one_pos x) * (𝕢 1 (point one_pos x : ℂ) ^ n)⁻¹ +
        c * (𝕢 1 (point one_pos x : ℂ) ^ 0 * (𝕢 1 (point one_pos x : ℂ) ^ n)⁻¹) := fun x => by
    rw [hc]
    ring
  simp only [h] at hi'
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
    hi, intervalIntegral.integral_const_mul, hq, mul_zero, add_zero] at hi'
  exact_mod_cast hi'.symm

/-- The exponent on the major arc, at `τ = (u + i) / s`, for `q`-exponent `s²`. -/
theorem saddle_exponent {s : ℝ} (hs : 0 < s) (u : ℝ) :
    2 * π * I / (s⁻¹ * u + s⁻¹ * I) - 2 * π * I * (s ^ 2 * (s⁻¹ * u + s⁻¹ * I)) =
      ((4 * π * s : ℝ) : ℂ) + -(((4 * π * s : ℝ) : ℂ) / 2) * u ^ 2 / (1 - u * I) := by
  obtain ⟨w, hw, -⟩ := inv_facts u
  have hne : (1 - u * I : ℂ) ≠ 0 := right_ne_zero_of_mul_eq_one hw
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have e : (s⁻¹ * u + s⁻¹ * I : ℂ) = I * (1 - u * I) / s := by
    push_cast
    field_simp
    linear_combination (u : ℂ) * I_sq
  have hv : ((1 - u * I : ℂ) - 1) ^ 2 = -u ^ 2 := by linear_combination (u : ℂ) ^ 2 * I_sq
  rw [e]
  generalize (1 - u * I : ℂ) = v at *
  have hI := I_ne_zero
  have a1 : 2 * π * I / (I * v / s) = 2 * π * s / v := by field_simp
  have a2 : 2 * π * I * (s ^ 2 * (I * v / s)) = -(2 * π * s * v) := by
    field_simp
    linear_combination I_sq
  rw [a1, a2]
  push_cast
  field_simp
  linear_combination 4 * hv

/-- The polar term of the integrand on the major arc. -/
def polarTerm (s x : ℝ) : ℂ :=
  cexp (2 * π * I / (x + s⁻¹ * I) - 2 * π * I * (s ^ 2 * (x + s⁻¹ * I)))

/-- The polar term is continuous on the real line. -/
theorem continuous_polarTerm {s : ℝ} (hs : 0 < s) : Continuous (polarTerm s) := by
  have hne : ∀ x : ℝ, (x + s⁻¹ * I : ℂ) ≠ 0 := fun x h => by
    have h1 := congrArg Complex.im h
    have h2 : (s⁻¹ : ℝ) ≠ 0 := (inv_pos.2 hs).ne'
    simp at h1
    exact hs.ne' h1
  have h1 : Continuous fun x : ℝ => (x + s⁻¹ * I : ℂ) := by fun_prop
  exact ((continuous_const.div h1 hne).sub
    (continuous_const.mul (continuous_const.mul h1))).cexp

/-- The integral of the polar term over the major arc is the saddle integral. -/
private theorem integral_polarTerm {s : ℝ} (hs : 0 < s) :
    ∫ x in (-s⁻¹ : ℝ)..s⁻¹, polarTerm s x =
      ((s⁻¹ * rexp (4 * π * s) : ℝ) : ℂ) * saddleIntegral (4 * π * s) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := -1) (b := 1) (polarTerm s) s⁻¹
  rw [mul_neg, mul_one] at h
  rw [← h, saddleIntegral, ofReal_mul, mul_assoc, ← intervalIntegral.integral_const_mul,
    Complex.real_smul]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [polarTerm]
  rw [ofReal_mul, saddle_exponent hs, Complex.exp_add, ofReal_exp]

/-- **Both arcs.** The coefficient of `qⁿ` is the saddle integral up to `O(exp (3 S / 4))`, where
`S = 4π √n`. -/
theorem coefficient_sub_saddle_le (h0 : b 0 = 1)
    (hJ : ∀ τ : ℍ, HasSum (fun k => (b k : ℂ) * 𝕢 1 τ ^ k) (𝕢 1 τ * J τ))
    (hS : ∀ τ : ℍ, J (ModularGroup.S • τ) = J τ) :
    ∃ D, 0 ≤ D ∧ ∀ n : ℕ, 4 ≤ n →
      ‖(b (n + 1) : ℂ) - (((√n)⁻¹ * rexp (4 * π * √n) : ℝ) : ℂ) * saddleIntegral (4 * π * √n)‖ ≤
        D * rexp (3 * π * √n) := by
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
    rw [smul_eq_of_expansion hJ hS] at h3
    have h4 := im_smul_le (τ := point hy x) (by rwa [point_im, point_re])
      (by rwa [point_re]) γ
    rw [point_im] at h4
    have h5 : 2 * π * (γ • point hy x).im ≤ π * s := by
      refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
      field_simp
    rw [hf, norm_mul, hq]
    calc ‖J (point hy x)‖ * rexp (2 * π * s)
        ≤ ((1 + C) * rexp (π * s)) * rexp (2 * π * s) := by
          gcongr
          exact h3.trans (by gcongr)
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
  -- the major arc
  have hmajor : ∀ x : ℝ, |x| ≤ s⁻¹ → ‖f x - polarTerm s x‖ ≤ (1 + C) * rexp (3 * π * s) := by
    intro x hx
    have hx2 : x ^ 2 ≤ s⁻¹ ^ 2 := by
      rw [← sq_abs]
      gcongr
    have him : 1 / 2 ≤ (ModularGroup.S • point hy x).im := by
      have h1 : Complex.normSq (UpperHalfPlane.denom ModularGroup.S (point hy x)) =
          x ^ 2 + s⁻¹ ^ 2 := by
        rw [ModularGroup.denom_S, Complex.normSq_apply, UpperHalfPlane.coe_re,
          UpperHalfPlane.coe_im, point_re, point_im]
        ring
      rw [ModularGroup.im_smul_eq_div_normSq, h1, point_im,
        div_le_div_iff₀ two_pos (by positivity)]
      nlinarith
    have h3 := (hreg _ him).1
    rw [hS] at h3
    have h4 : (𝕢 1 ((ModularGroup.S • point hy x : ℍ) : ℂ))⁻¹ =
        cexp (2 * π * I / (x + s⁻¹ * I)) := by
      rw [UpperHalfPlane.modular_S_smul]
      change (cexp (2 * π * I * (-(x + s⁻¹ * I : ℂ))⁻¹ / (1 : ℝ)))⁻¹ = _
      rw [← Complex.exp_neg, ofReal_one, div_one, inv_neg, mul_neg, neg_neg, div_eq_mul_inv]
    have h5 : polarTerm s x = cexp (2 * π * I / (x + s⁻¹ * I)) *
        (𝕢 1 (point hy x : ℂ) ^ n)⁻¹ := by
      rw [polarTerm, sub_eq_add_neg, Complex.exp_add]
      congr 1
      change _ = (cexp (2 * π * I * (x + s⁻¹ * I) / (1 : ℝ)) ^ n)⁻¹
      rw [← Complex.exp_natCast_mul, ← Complex.exp_neg, ← ofReal_natCast n, ← hsn]
      congr 1
      push_cast
      ring
    rw [h4] at h3
    rw [h5, hf]
    simp only
    rw [← sub_mul, norm_mul, hq]
    gcongr
    linarith
  have hfint : ∀ a c : ℝ, IntervalIntegrable f volume a c := fun a c => hfc.intervalIntegrable a c
  have hgint := (continuous_polarTerm hs0).intervalIntegrable (μ := volume) (-s⁻¹) s⁻¹
  have hsplit : (∫ x in (-(1 / 2) : ℝ)..(1 / 2), f x) - ∫ x in (-s⁻¹ : ℝ)..s⁻¹, polarTerm s x =
      (∫ x in (-(1 / 2) : ℝ)..(-s⁻¹), f x) + (∫ x in (-s⁻¹ : ℝ)..s⁻¹, (f x - polarTerm s x)) +
        ∫ x in s⁻¹..(1 / 2), f x := by
    rw [intervalIntegral.integral_sub (hfint _ _) hgint,
      ← intervalIntegral.integral_add_adjacent_intervals (hfint (-(1 / 2)) (-s⁻¹)) (hfint _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hfint (-s⁻¹) s⁻¹) (hfint _ _)]
    ring
  rw [← hfi, ← integral_polarTerm hs0, hsplit]
  generalize hE : (1 + C) * rexp (3 * π * s) = E at *
  have i1 := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (C := E)
    (a := -(1 / 2)) (b := -s⁻¹) fun x hx => by
      rw [Set.uIoc_of_le (by linarith)] at hx
      have : |x| = -x := abs_of_nonpos (by linarith [hx.2])
      exact hminor x (by linarith [hx.2]) (by linarith [hx.1])
  have i2 := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => f x - polarTerm s x) (C := E) (a := -s⁻¹) (b := s⁻¹) fun x hx => by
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

/-- The leading term `4√2 π^(3/2) exp S S^(-3/2)` of the coefficients, at `S = 4π √n`. -/
def leadingTerm (S : ℝ) : ℝ := 4 * √2 * π ^ (3 / 2 : ℝ) * rexp S * S ^ (-(3 / 2) : ℝ)

/-- The leading term is positive. -/
theorem leadingTerm_pos {S : ℝ} (hS : 0 < S) : 0 < leadingTerm S := by
  unfold leadingTerm
  positivity

private theorem leadingTerm_eq {S : ℝ} (hS : 0 < S) :
    leadingTerm S = 4 * π / S * rexp S * √(2 * π / S) := by
  have e1 : π ^ (3 / 2 : ℝ) = π * √π := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have e2 : S ^ (-(3 / 2) : ℝ) = (S * √S)⁻¹ := by
    rw [Real.rpow_neg hS.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hS,
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [leadingTerm, e1, e2, Real.sqrt_div (by positivity), Real.sqrt_mul two_pos.le]
  have : √S ≠ 0 := (Real.sqrt_pos.2 hS).ne'
  field_simp

private theorem exp_le_leadingTerm {S : ℝ} (hS : 1 ≤ S) :
    rexp (3 / 4 * S) ≤ 6144 / S ^ 2 * leadingTerm S := by
  have hS0 : 0 < S := one_pos.trans_le hS
  have h1 := (sqrt_bounds hS).2.2
  have h2 := Real.pow_div_factorial_le_exp (x := S / 4) (by positivity) 4
  norm_num [Nat.factorial] at h2
  have h3 : S ^ 4 ≤ 6144 * rexp (S / 4) := by linarith
  have h4 : rexp S / S ^ 2 ≤ leadingTerm S := by
    rw [leadingTerm_eq hS0]
    calc rexp S / S ^ 2 = 1 / S * rexp S * (1 / S) := by field_simp
      _ ≤ _ := by
        gcongr
        linarith [Real.pi_gt_three]
  calc rexp (3 / 4 * S) = rexp (3 / 4 * S) * S ^ 4 / S ^ 4 := by field_simp
    _ ≤ rexp (3 / 4 * S) * (6144 * rexp (S / 4)) / S ^ 4 := by gcongr
    _ = 6144 * (rexp (3 / 4 * S) * rexp (S / 4)) / S ^ 4 := by ring
    _ = 6144 / S ^ 2 * (rexp S / S ^ 2) := by
      rw [← Real.exp_add, show 3 / 4 * S + S / 4 = S by ring]
      field_simp
    _ ≤ _ := by gcongr

/-- **Two terms of the expansion.** For real `b` with `b(0) = 1` whose series
`q⁻¹ ∑ₖ b(k) qᵏ` is invariant under `τ ↦ -1/τ`, and `S = 4π √n`,
`b(n + 1) = 4√2 π^(3/2) exp S S^(-3/2) (1 - 3 / (8 S) + O(S⁻²))`, uniformly in `n ≥ 4`. -/
theorem exists_coefficient_expansion (h0 : b 0 = 1)
    (hJ : ∀ τ : ℍ, HasSum (fun k => (b k : ℂ) * 𝕢 1 τ ^ k) (𝕢 1 τ * J τ))
    (hS : ∀ τ : ℍ, J (ModularGroup.S • τ) = J τ) :
    ∃ C, ∀ n : ℕ, 4 ≤ n →
      |b (n + 1) / leadingTerm (4 * π * √n) - (1 - 3 / (8 * (4 * π * √n)))| ≤
        C / (4 * π * √n) ^ 2 := by
  obtain ⟨D, hD, h⟩ := coefficient_sub_saddle_le h0 hJ hS
  refine ⟨D * 6144 + 25 * 10 ^ 8, fun n hn => ?_⟩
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
  have hL := leadingTerm_pos hT0
  have hI := norm_saddleIntegral_sub_le hT1
  have hA : 0 ≤ 4 * π / T * rexp T := by positivity
  have h4 : ‖(b (n + 1) : ℂ) - (leadingTerm T * (1 - 3 / (8 * T)) : ℝ)‖ ≤
      D * (6144 / T ^ 2 * leadingTerm T) + 25 * 10 ^ 8 / T ^ 2 * leadingTerm T := by
    have e : (b (n + 1) : ℂ) - (leadingTerm T * (1 - 3 / (8 * T)) : ℝ) =
        ((b (n + 1) : ℂ) - ((4 * π / T * rexp T : ℝ) : ℂ) * saddleIntegral T) +
          ((4 * π / T * rexp T : ℝ) : ℂ) *
            (saddleIntegral T - (√(2 * π / T) * (1 - 3 / (8 * T)) : ℝ)) := by
      rw [leadingTerm_eq hT0]
      push_cast
      ring
    rw [e]
    refine norm_add_le_of_le (h.trans (by gcongr; exact exp_le_leadingTerm hT1)) ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA]
    refine (mul_le_mul_of_nonneg_left hI hA).trans (le_of_eq ?_)
    rw [leadingTerm_eq hT0]
    ring
  rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h4
  have e2 : b (n + 1) / leadingTerm T - (1 - 3 / (8 * T)) =
      (b (n + 1) - leadingTerm T * (1 - 3 / (8 * T))) / leadingTerm T := by
    field_simp
  rw [e2, abs_div, abs_of_pos hL, div_le_iff₀ hL]
  refine h4.trans (le_of_eq ?_)
  ring

/-- `S = 4π √n` tends to infinity. -/
theorem tendsto_growth : Tendsto (fun n : ℕ => 4 * π * √(n : ℝ)) atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)

/-- **The asymptotic formula** `b(n + 1) ∼ 4√2 π^(3/2) exp S S^(-3/2)`, `S = 4π √n`. -/
theorem tendsto_coefficient_div (h0 : b 0 = 1)
    (hJ : ∀ τ : ℍ, HasSum (fun k => (b k : ℂ) * 𝕢 1 τ ^ k) (𝕢 1 τ * J τ))
    (hS : ∀ τ : ℍ, J (ModularGroup.S • τ) = J τ) :
    Tendsto (fun n : ℕ => b (n + 1) / leadingTerm (4 * π * √n)) atTop (𝓝 1) := by
  obtain ⟨C, h⟩ := exists_coefficient_expansion h0 hJ hS
  have h1 : Tendsto (fun n : ℕ => C / (4 * π * √(n : ℝ)) ^ 2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_growth).const_div_atTop C
  have h2 : Tendsto (fun n : ℕ => 1 - 3 / (8 * (4 * π * √(n : ℝ)))) atTop (𝓝 (1 - 0)) :=
    ((tendsto_growth.const_mul_atTop (by norm_num)).const_div_atTop 3).const_sub 1
  have h3 := squeeze_zero_norm' ((eventually_ge_atTop 4).mono fun n hn =>
    (Real.norm_eq_abs _).trans_le (h n hn)) h1
  simpa using h3.add h2

/-- **The logarithm of the coefficients:** with `S = 4π √n`,
`log b(n + 1) = S - (3/2) log S + log (4√2 π^(3/2)) + o(1)`. -/
theorem tendsto_log_coefficient (h0 : b 0 = 1)
    (hJ : ∀ τ : ℍ, HasSum (fun k => (b k : ℂ) * 𝕢 1 τ ^ k) (𝕢 1 τ * J τ))
    (hS : ∀ τ : ℍ, J (ModularGroup.S • τ) = J τ) :
    Tendsto (fun n : ℕ => Real.log (b (n + 1)) - 4 * π * √n + 3 / 2 * Real.log (4 * π * √n))
      atTop (𝓝 (Real.log (4 * √2 * π ^ (3 / 2 : ℝ)))) := by
  have h := tendsto_coefficient_div h0 hJ hS
  have h1 := (h.log one_ne_zero).add_const (Real.log (4 * √2 * π ^ (3 / 2 : ℝ)))
  rw [Real.log_one, zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [h.eventually_ne one_ne_zero, tendsto_growth.eventually_gt_atTop 0] with n hn hT
  generalize 4 * π * √(n : ℝ) = T at *
  have hL := leadingTerm_pos hT
  have hbn : b (n + 1) ≠ 0 := fun h => hn (by rw [h, zero_div])
  rw [Real.log_div hbn hL.ne', leadingTerm, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_rpow hT]
  ring

end Arcs

end SKEFTHawking.PolarContour
