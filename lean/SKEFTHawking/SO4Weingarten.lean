import SKEFTHawking.Basic
import SKEFTHawking.FermionBag4D
import SKEFTHawking.ADW.SO4LinkMoments

/-!
# SO(4) link integrals and the surrogate bond weight

**Link integrals.** The first section states the second and fourth moments of an SO(4) link matrix
as integrals over the normalized Haar measure. They follow from `ADW.SO4LinkMoments`, which has the
moments of `O · M` for a real matrix `M`.

* `weingarten_second_moment`: `⟨O_ab O_cd⟩ = δ_ac δ_bd / 4`.
* `weingarten_fourth_weights`: the weight of two equal pairings is `5/72`, the weight of two
  different pairings is `-1/72`, and the weight of the two `ε` tensors is `1/24`.
* `weingarten_fourth_contraction`: these weights, counted with their three, six and twenty-four
  terms, give `⟨(O·M)⁴⟩`.
* `rankOne_quartic_opposes`: for a source of rank one the quadratic term of `log ⟨exp(O·M)⟩` is
  positive and the quartic term is negative.

**Surrogate bond weight.** The second section is about the expression
`(1/4) f_x f_y + (1/24) f_x² f_y²` in occupation fractions `f`. It is a model with chosen
coefficients. It is not the result of the link integral: there the first term is quadratic in the
source, and the quartic term of a rank-one source has the opposite sign. The lemmas are statements
about this expression only.

**Scope.** `M` is a real matrix. The source of the lattice model is a bilinear in Grassmann
variables and is not treated here.

## References

- B. Collins and P. Śniady, Commun. Math. Phys. 264 (2006), for the weights
- N. Kawamoto and J. Smit, Nucl. Phys. B 192 (1981)
-/

noncomputable section

open Real

/-! ## Link integrals -/

section LinkIntegrals

open MeasureTheory Matrix SKEFTHawking.ADW.SO4LinkMoments
open SKEFTHawking.ADW.FiniteGrassmannDiracBerezin

/-- **Second moments of an SO(4) link**: `⟨O_ab O_cd⟩ = δ_ac δ_bd / 4`. -/
theorem weingarten_second_moment (a b c d : Fin 4) :
    ∫ U, so4OfPair U a b * so4OfPair U c d ∂spin4Haar = if a = c ∧ b = d then 1 / 4 else 0 := by
  have h := linkSource_mul (Matrix.single a b 1) (Matrix.single c d 1)
  simp only [linkSource, Matrix.single_apply, mul_ite, mul_one, mul_zero, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  rw [h]
  rcases eq_or_ne a c with rfl | h1
  · rcases eq_or_ne b d with rfl | h2
    · simp
    · simp [h2]
  · simp [h1]

/-- **The weights of the fourth moments.** The row indices and the column indices of four entries
each have three pairings. Two equal pairings have the weight `5/72`, two different ones `-1/72`,
and the product of the two `ε` tensors `1/24`. Each integral below isolates one weight. -/
theorem weingarten_fourth_weights :
    ∫ U, so4OfPair U 0 0 ^ 2 * so4OfPair U 1 1 ^ 2 ∂spin4Haar = 5 / 72 ∧
      ∫ U, so4OfPair U 0 0 * so4OfPair U 0 1 * so4OfPair U 1 0 * so4OfPair U 1 1 ∂spin4Haar =
        -1 / 72 ∧
      ∫ U, so4OfPair U 0 0 * so4OfPair U 1 1 * so4OfPair U 2 2 * so4OfPair U 3 3 ∂spin4Haar =
        1 / 24 :=
  ⟨pairWeight_diagonal, pairWeight_offDiagonal, epsilonWeight⟩

/-- **The fourth moment from the weights**: three equal pairs of pairings give `(tr MᵀM)²`, six
different ones give `tr (MᵀM)²`, and the contraction of the two `ε` tensors gives `24 det M`. -/
theorem weingarten_fourth_contraction (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ∫ U, linkSource M U ^ 4 ∂spin4Haar =
      3 * (∫ U, so4OfPair U 0 0 ^ 2 * so4OfPair U 1 1 ^ 2 ∂spin4Haar) * (Mᵀ * M).trace ^ 2 +
        6 * (∫ U, so4OfPair U 0 0 * so4OfPair U 0 1 * so4OfPair U 1 0 * so4OfPair U 1 1
          ∂spin4Haar) * ((Mᵀ * M) * (Mᵀ * M)).trace +
        24 * (∫ U, so4OfPair U 0 0 * so4OfPair U 1 1 * so4OfPair U 2 2 * so4OfPair U 3 3
          ∂spin4Haar) * M.det := by
  rw [linkSource_fourth, pairWeight_diagonal, pairWeight_offDiagonal, epsilonWeight]
  ring

/-- **The quartic term opposes the quadratic term for a rank-one source.** For `M = z u vᵀ` with
unit vectors and `z ≠ 0` the second derivative of `t ↦ log ⟨exp(t O·M)⟩` at zero is positive and the
fourth derivative is negative. For other sources the quartic term can be positive, see
`log_linkSource_one`. -/
theorem rankOne_quartic_opposes {z : ℝ} (hz : z ≠ 0) {u v : Fin 4 → ℝ}
    (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1) :
    0 < iteratedDeriv 2 (fun t ↦ Real.log
        (∫ U, Real.exp (t * linkSource (z • vecMulVec u v) U) ∂spin4Haar)) 0 ∧
      iteratedDeriv 4 (fun t ↦ Real.log
        (∫ U, Real.exp (t * linkSource (z • vecMulVec u v) U) ∂spin4Haar)) 0 < 0 := by
  obtain ⟨h2, h4⟩ := log_linkSource_rankOne z hu hv
  have h : 0 < z ^ 2 := by positivity
  have h' : 0 < z ^ 4 := by positivity
  constructor <;> linarith

end LinkIntegrals

/-! ## The surrogate bond weight in occupation fractions -/

/-- The first term of the surrogate bond weight is not negative for non-negative occupations. The
coefficient `1/4` is a choice of the model. -/
theorem fundamental_channel_nonneg (n_x n_y N : ℝ) (hx : 0 ≤ n_x) (hy : 0 ≤ n_y) (hN : 0 < N) :
    0 ≤ (1 / 4) * (n_x / N) * (n_y / N) := by
  positivity

/-- The second term of the surrogate bond weight is not negative. The coefficient `1/24` is a choice
of the model; the link integral gives a quartic term of the opposite sign for a rank-one source, see
`rankOne_quartic_opposes`. -/
theorem adjoint_channel_nonneg (n_x n_y N : ℝ) :
    0 ≤ (1 / 24) * (n_x / N) ^ 2 * (n_y / N) ^ 2 := by
  positivity

/-- The surrogate bond weight is not negative for non-negative occupations. -/
theorem total_bond_nonneg (n_x n_y N : ℝ) (hx : 0 ≤ n_x) (hy : 0 ≤ n_y) (hN : 0 < N) :
    0 ≤ (1 / 4) * (n_x / N) * (n_y / N) + (1 / 24) * (n_x / N) ^ 2 * (n_y / N) ^ 2 := by
  positivity

/-- For `g ≤ 0` the surrogate bond action, which is linear in `g`, is not positive. After the exact
link integral the quadratic term does not depend on the sign of the source, see
`SKEFTHawking.ADW.SO4LinkMoments.log_linkSource_second`. -/
theorem attractive_bond_action_nonpos (g n_x n_y N : ℝ)
    (hg : g ≤ 0) (hx : 0 ≤ n_x) (hy : 0 ≤ n_y) (hN : 0 < N) :
    g * ((1 / 4) * (n_x / N) * (n_y / N) + (1 / 24) * (n_x / N) ^ 2 * (n_y / N) ^ 2) ≤ 0 := by
  exact mul_nonpos_of_nonpos_of_nonneg hg ( by positivity )

/-! ## Arithmetic of dimensions -/

/-- `2 · 2 = 4`, the dimension of the vector of SO(4) as a product of two doublets. Arithmetic only;
no representation is constructed here. -/
theorem so4_fundamental_dim : (2 : ℕ) * 2 = 4 := by
  grind +splitImp

/-- `1 + 3 + 3 + 9 = 16`, the dimensions in the product of two SO(4) vectors. Arithmetic only; the
decomposition is not proved here. -/
theorem so4_tensor_product_decomp : 1 + 3 + 3 + 9 = (16 : ℕ) := by
  norm_num

/-! ## Planck occupation -/

/-- The Planck occupation `1/(exp x - 1)` is positive for `x > 0`. -/
theorem planck_nonneg (x : ℝ) (hx : 0 < x) :
    0 < 1 / (Real.exp x - 1) := by
  exact one_div_pos.mpr ( by linarith [ Real.add_one_le_exp x ] )

/-- `exp x > 1` for `x > 0`, for the denominator of the Planck occupation. -/
theorem exp_gt_one_of_pos (x : ℝ) (hx : 0 < x) :
    1 < Real.exp x := by
  aesop

/-- The Planck occupation decreases strictly in `x > 0`. -/
theorem planck_monotone (x₁ x₂ : ℝ) (hx₁ : 0 < x₁) (hx₂ : x₁ < x₂) :
    1 / (Real.exp x₂ - 1) < 1 / (Real.exp x₁ - 1) := by
  gcongr ; aesop

end
