import Mathlib

/-!
# Entanglement of a Hawking pair when one partner loses quanta

A Hawking pair is modelled as a two-mode squeezed vacuum with squeezing `r`, where
`exp (-2 r) = tanh (ω / (4 T))`. Covariance matrices use the convention in which the vacuum is
the identity matrix, and quadratures are ordered `(x₁, p₁, x₂, p₂)`. After the pair is made, the
outgoing mode (mode 1) exchanges the fraction `δ` of its quanta with an environment mode of mean
occupation `m`; the partner (mode 2) is untouched.

The file computes the spectrum of `i Ω σ̃` for the partially transposed covariance matrix `σ̃`,
and from it the logarithmic negativity, exactly:

* `charpoly_ptCov`: the eigenvalues of `i Ω σ̃` are `±ν₋, ±ν₊`.
* `lossyLogNeg_pos_iff`: the logarithmic negativity is positive exactly when
  `δ (1 + m) < 1`, whatever `r ≠ 0`.
* `lossyLogNeg_strictAntiOn`: strict decrease in `δ` up to that threshold.
* `lossyLogNeg_lt_ceiling`, `tendsto_lossyLogNeg_ceiling`: a ceiling for every squeezing, sharp
  for strong squeezing.
* `hasDerivAt_fractionalLoss`, `hasDerivAt_hawking_fractionalLoss`: the first order fractional
  loss, with its limits and its value at `ω = T`.

These are standard facts of Gaussian quantum information (Simon 2000; Vidal and Werner 2002;
Weedbrook et al. 2012) and no novelty is claimed. Assumptions of the model: loss acts after the
pair is made and on one mode only; there is no dispersion and no mixing with other modes.

Positive negativity implies entanglement (Peres), and for two-mode Gaussian states zero negativity
implies separability (Simon 2000). Neither implication is proved here. That `lossyCov` is the
covariance matrix of a state is not proved either.
-/

namespace SKEFTHawking.LossyPairEntanglement

open Filter Topology

noncomputable section

/-! ## The covariance matrix -/

/-- The two-mode squeezing transformation of the quadratures `(x₁, p₁, x₂, p₂)`. -/
def pairSqueezer (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cosh r, 0, Real.sinh r, 0;
     0, Real.cosh r, 0, -Real.sinh r;
     Real.sinh r, 0, Real.cosh r, 0;
     0, -Real.sinh r, 0, Real.cosh r]

/-- The symplectic form for the ordering `(x₁, p₁, x₂, p₂)`. -/
def symplecticForm : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

/-- Covariance matrix of the two-mode squeezed vacuum: the squeezer applied to the vacuum, whose
covariance matrix is the identity. -/
def pairCov (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := pairSqueezer r * (pairSqueezer r).transpose

/-- Quadrature attenuation of mode 1 by the amplitude `√(1 - δ)`. -/
def lossAttenuation (δ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![√(1 - δ), √(1 - δ), 1, 1]

/-- Noise that an environment mode of mean occupation `m` adds to mode 1. -/
def lossNoise (δ m : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![δ * (2 * m + 1), δ * (2 * m + 1), 0, 0]

/-- Covariance matrix after mode 1 has lost the fraction `δ` to the environment. -/
def lossyCov (r δ m : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  lossAttenuation δ * pairCov r * (lossAttenuation δ).transpose + lossNoise δ m

/-- Quadrature variance of the outgoing mode after the loss. -/
def outVar (r δ m : ℝ) : ℝ := (1 - δ) * Real.cosh (2 * r) + δ * (2 * m + 1)

/-- Correlation between the outgoing mode and its partner after the loss. -/
def pairCorr (r δ : ℝ) : ℝ := √(1 - δ) * Real.sinh (2 * r)

/-- The squeezer is symplectic, so it is implemented by a Gaussian unitary. -/
theorem pairSqueezer_symplectic (r : ℝ) :
    pairSqueezer r * symplecticForm * (pairSqueezer r).transpose = symplecticForm := by
  have h := Real.cosh_sq r
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairSqueezer, symplecticForm, Matrix.mul_apply, Fin.sum_univ_four] <;> nlinarith [h]

/-- Covariance matrix of the two-mode squeezed vacuum, entry by entry. -/
theorem pairCov_eq (r : ℝ) :
    pairCov r =
      !![Real.cosh (2 * r), 0, Real.sinh (2 * r), 0;
         0, Real.cosh (2 * r), 0, -Real.sinh (2 * r);
         Real.sinh (2 * r), 0, Real.cosh (2 * r), 0;
         0, -Real.sinh (2 * r), 0, Real.cosh (2 * r)] := by
  have hc := Real.cosh_two_mul r
  have hs := Real.sinh_two_mul r
  ext i j
  rw [pairCov, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [pairSqueezer, hc, hs] <;> ring

/-- The covariance matrix after loss, entry by entry. -/
theorem lossyCov_eq {δ : ℝ} (r m : ℝ) (h1 : δ ≤ 1) :
    lossyCov r δ m =
      !![outVar r δ m, 0, pairCorr r δ, 0;
         0, outVar r δ m, 0, -pairCorr r δ;
         pairCorr r δ, 0, Real.cosh (2 * r), 0;
         0, -pairCorr r δ, 0, Real.cosh (2 * r)] := by
  have hs : √(1 - δ) * √(1 - δ) = 1 - δ := Real.mul_self_sqrt (by linarith)
  rw [lossyCov, pairCov_eq, lossAttenuation, lossNoise, Matrix.diagonal_transpose]
  ext i j
  rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [outVar, pairCorr] <;>
    first
      | ring1
      | linear_combination Real.cosh (2 * r) * hs

/-- Partial transpose of the covariance matrix: the momentum of mode 2 is reversed. -/
def ptCov (r δ m : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 1, 1, -1] * lossyCov r δ m * Matrix.diagonal ![1, 1, 1, -1]

/-- The partially transposed covariance matrix, entry by entry. -/
theorem ptCov_eq {δ : ℝ} (r m : ℝ) (h1 : δ ≤ 1) :
    ptCov r δ m =
      !![outVar r δ m, 0, pairCorr r δ, 0;
         0, outVar r δ m, 0, pairCorr r δ;
         pairCorr r δ, 0, Real.cosh (2 * r), 0;
         0, pairCorr r δ, 0, Real.cosh (2 * r)] := by
  rw [ptCov, lossyCov_eq r m h1]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp

private theorem charpoly_standard {a b c u v : ℝ} (ha : u + v = a + b)
    (hm : u * v = a * b - c ^ 2) :
    (Complex.I • (symplecticForm *
      !![a, 0, c, 0; 0, a, 0, c; c, 0, b, 0; 0, c, 0, b]).map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (u : ℂ)) * (Polynomial.X + Polynomial.C (u : ℂ)) *
        ((Polynomial.X - Polynomial.C (v : ℂ)) * (Polynomial.X + Polynomial.C (v : ℂ))) := by
  have hM : Complex.I • (symplecticForm *
      !![a, 0, c, 0; 0, a, 0, c; c, 0, b, 0; 0, c, 0, b]).map Complex.ofReal =
      !![0, Complex.I * a, 0, Complex.I * c;
         -(Complex.I * a), 0, -(Complex.I * c), 0;
         0, Complex.I * c, 0, Complex.I * b;
         -(Complex.I * c), 0, -(Complex.I * b), 0] := by
    ext i j
    rw [Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [symplecticForm]
  have hadd := congrArg (fun x : ℝ => Polynomial.C (x : ℂ)) ha
  have hmul := congrArg (fun x : ℝ => Polynomial.C (x : ℂ)) hm
  have hI : (Polynomial.C Complex.I) ^ 2 = -1 := by
    rw [← Polynomial.C_pow, Complex.I_sq]; simp
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow] at hadd hmul
  rw [hM, Matrix.charpoly, Matrix.det_succ_row_zero]
  simp [Matrix.charmatrix_apply, Matrix.det_fin_three, Fin.sum_univ_succ, Fin.succAbove]
  generalize Polynomial.C (a : ℂ) = a' at *
  generalize Polynomial.C (b : ℂ) = b' at *
  generalize Polynomial.C (c : ℂ) = c' at *
  generalize Polynomial.C (u : ℂ) = u' at *
  generalize Polynomial.C (v : ℂ) = v' at *
  generalize Polynomial.C Complex.I = i at *
  generalize (Polynomial.X : Polynomial ℂ) = x at *
  linear_combination ((a' ^ 2 + b' ^ 2 + 2 * c' ^ 2) * x ^ 2 +
      (a' * b' - c' ^ 2) ^ 2 * (i ^ 2 - 1)) * hI +
    x ^ 2 * (u' + v' + a' + b') * hadd - (2 * x ^ 2 + u' * v' + a' * b' - c' ^ 2) * hmul

/-- Smaller symplectic eigenvalue of the partially transposed covariance matrix; see
`charpoly_ptCov`. -/
def nuMinus (r δ m : ℝ) : ℝ :=
  ((outVar r δ m + Real.cosh (2 * r)) -
    √((outVar r δ m - Real.cosh (2 * r)) ^ 2 + 4 * pairCorr r δ ^ 2)) / 2

/-- Larger symplectic eigenvalue of the partially transposed covariance matrix; see
`charpoly_ptCov`. -/
def nuPlus (r δ m : ℝ) : ℝ :=
  ((outVar r δ m + Real.cosh (2 * r)) +
    √((outVar r δ m - Real.cosh (2 * r)) ^ 2 + 4 * pairCorr r δ ^ 2)) / 2

private theorem nu_add (r δ m : ℝ) :
    nuMinus r δ m + nuPlus r δ m = outVar r δ m + Real.cosh (2 * r) := by
  unfold nuMinus nuPlus; ring

private theorem nu_mul (r δ m : ℝ) :
    nuMinus r δ m * nuPlus r δ m = outVar r δ m * Real.cosh (2 * r) - pairCorr r δ ^ 2 := by
  have h := Real.sq_sqrt
    (show 0 ≤ (outVar r δ m - Real.cosh (2 * r)) ^ 2 + 4 * pairCorr r δ ^ 2 by positivity)
  unfold nuMinus nuPlus
  linear_combination (-1 / 4 : ℝ) * h

/-- **Symplectic spectrum of the partial transpose.** The characteristic polynomial of `i Ω σ̃`
is `(X - ν₋) (X + ν₋) (X - ν₊) (X + ν₊)`, so `ν₋` and `ν₊` are the symplectic eigenvalues. -/
theorem charpoly_ptCov {δ : ℝ} (r m : ℝ) (h1 : δ ≤ 1) :
    (Complex.I • (symplecticForm * ptCov r δ m).map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (nuMinus r δ m : ℂ)) *
        (Polynomial.X + Polynomial.C (nuMinus r δ m : ℂ)) *
        ((Polynomial.X - Polynomial.C (nuPlus r δ m : ℂ)) *
        (Polynomial.X + Polynomial.C (nuPlus r δ m : ℂ))) := by
  rw [ptCov_eq r m h1]
  exact charpoly_standard (nu_add r δ m) (nu_mul r δ m)

/-! ## The characteristic quadratic -/

private theorem nu_factor {δ : ℝ} (r m x : ℝ) (h1 : δ ≤ 1) :
    (x - nuMinus r δ m) * (x - nuPlus r δ m) =
      x ^ 2 + (1 - δ) - δ * (2 * m + 1) * x +
        Real.cosh (2 * r) * (δ * (2 * m + 1) - (2 - δ) * x) := by
  have hs : √(1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hc := Real.cosh_sq (2 * r)
  have ha := nu_add r δ m
  have hm := nu_mul r δ m
  have hC : pairCorr r δ ^ 2 = (1 - δ) * (Real.cosh (2 * r) ^ 2 - 1) := by
    rw [pairCorr, mul_pow, hs, hc]; ring
  rw [hC] at hm
  unfold outVar at ha hm
  linear_combination hm - x * ha

/-- The two symplectic eigenvalues are ordered. -/
theorem nuMinus_le_nuPlus (r δ m : ℝ) : nuMinus r δ m ≤ nuPlus r δ m := by
  have := Real.sqrt_nonneg ((outVar r δ m - Real.cosh (2 * r)) ^ 2 + 4 * pairCorr r δ ^ 2)
  unfold nuMinus nuPlus; linarith

private theorem one_lt_cosh_two {r : ℝ} (hr : r ≠ 0) : 1 < Real.cosh (2 * r) :=
  Real.one_lt_cosh.mpr (by simpa using hr)

/-- The larger symplectic eigenvalue is at least one, so only `ν₋` enters the negativity. -/
theorem one_le_nuPlus {r δ m : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hm : 0 ≤ m) :
    1 ≤ nuPlus r δ m := by
  have hc := Real.one_le_cosh (2 * r)
  have := nuMinus_le_nuPlus r δ m
  have ha := nu_add r δ m
  unfold outVar at ha
  nlinarith [mul_nonneg h0 hm, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hc)]

private theorem one_lt_nuPlus {r δ m : ℝ} (hr : r ≠ 0) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hm : 0 ≤ m) :
    1 < nuPlus r δ m := by
  have hc := one_lt_cosh_two hr
  have := nuMinus_le_nuPlus r δ m
  have ha := nu_add r δ m
  unfold outVar at ha
  nlinarith [mul_nonneg h0 hm, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hc.le)]

/-- The smaller symplectic eigenvalue is positive, so its logarithm is meaningful. -/
theorem nuMinus_pos {r δ m : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hm : 0 ≤ m) : 0 < nuMinus r δ m := by
  have hp := one_le_nuPlus (r := r) h0 h1 hm
  have hc := Real.one_le_cosh (2 * r)
  have hf := nu_factor r m 0 h1
  have h2 : δ * 1 ≤ δ * (Real.cosh (2 * r) * (2 * m + 1)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) h0
  have : 0 < nuMinus r δ m * nuPlus r δ m := by nlinarith
  exact pos_of_mul_pos_left this (by linarith)

private theorem lt_nuMinus_of {r δ m x : ℝ} (hx : x ≤ nuPlus r δ m)
    (h : 0 < (x - nuMinus r δ m) * (x - nuPlus r δ m)) : x < nuMinus r δ m := by
  by_contra hn
  nlinarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp hn)) (sub_nonneg.mpr hx)]

private theorem nuMinus_lt_of {r δ m x : ℝ}
    (h : (x - nuMinus r δ m) * (x - nuPlus r δ m) < 0) : nuMinus r δ m < x := by
  by_contra hn
  have h' := not_lt.mp hn
  nlinarith [mul_nonneg (sub_nonneg.mpr h')
    (sub_nonneg.mpr (h'.trans (nuMinus_le_nuPlus r δ m)))]

private theorem nu_factor_one {r δ m : ℝ} (h1 : δ ≤ 1) :
    (1 - nuMinus r δ m) * (1 - nuPlus r δ m) =
      2 * (Real.cosh (2 * r) - 1) * (δ * (1 + m) - 1) := by
  rw [nu_factor r m 1 h1]; ring

/-- The partial transpose violates the uncertainty bound `1 ≤ ν₋` exactly when
`δ (1 + m) < 1`. -/
theorem nuMinus_lt_one_iff {r δ m : ℝ} (hr : r ≠ 0) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hm : 0 ≤ m) :
    nuMinus r δ m < 1 ↔ δ * (1 + m) < 1 := by
  have hc := one_lt_cosh_two hr
  have hp := one_lt_nuPlus hr h0 h1 hm
  have hf := nu_factor_one (r := r) (m := m) h1
  constructor
  · intro h
    by_contra hn
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hp),
      mul_nonneg (sub_pos.mpr hc).le (sub_nonneg.mpr (not_lt.mp hn))]
  · intro h
    refine nuMinus_lt_of ?_
    nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr h)]

private theorem nuMinus_le_one {r δ m : ℝ} (hr : r ≠ 0) (h0 : 0 ≤ δ) (hm : 0 ≤ m)
    (h : δ * (1 + m) ≤ 1) : nuMinus r δ m ≤ 1 := by
  have h1 : δ ≤ 1 := by nlinarith [mul_nonneg h0 hm]
  have hc := one_lt_cosh_two hr
  have hp := one_lt_nuPlus hr h0 h1 hm
  have hf := nu_factor_one (r := r) (m := m) h1
  by_contra hn
  nlinarith [mul_pos (sub_pos.mpr (not_le.mp hn)) (sub_pos.mpr hp),
    mul_nonneg (sub_pos.mpr hc).le (sub_nonneg.mpr h)]

/-! ## Logarithmic negativity -/

/-- Logarithmic negativity `max (0, -log₂ ν₋)` of the pair after the loss (Vidal and Werner). -/
def lossyLogNeg (r δ m : ℝ) : ℝ := max 0 (-Real.logb 2 (nuMinus r δ m))

/-- **Exact threshold, for every environment temperature.** For any nonzero squeezing the pair
has positive logarithmic negativity exactly when `δ (1 + m) < 1`. The squeezing drops out. -/
theorem lossyLogNeg_pos_iff {r δ m : ℝ} (hr : r ≠ 0) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hm : 0 ≤ m) :
    0 < lossyLogNeg r δ m ↔ δ * (1 + m) < 1 := by
  rw [← nuMinus_lt_one_iff hr h0 h1 hm, lossyLogNeg, lt_max_iff]
  simp only [lt_irrefl, false_or, Left.neg_pos_iff]
  exact Real.logb_neg_iff (by norm_num) (nuMinus_pos h0 h1 hm)

/-- **Sudden death in a warm environment.** The logarithmic negativity vanishes exactly when the
lost fraction reaches `1 / (1 + m)`. That the state is then separable is Simon's criterion and is
not proved here. -/
theorem lossyLogNeg_eq_zero_iff {r δ m : ℝ} (hr : r ≠ 0) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hm : 0 ≤ m) : lossyLogNeg r δ m = 0 ↔ 1 / (1 + m) ≤ δ := by
  have h := lossyLogNeg_pos_iff hr h0 h1 hm
  have hnn : 0 ≤ lossyLogNeg r δ m := le_max_left _ _
  rw [div_le_iff₀ (by linarith), ← not_lt, ← h, not_lt]
  exact ⟨fun h => h.le, fun h => le_antisymm h hnn⟩

/-- With an environment in its vacuum, entanglement survives every loss short of total loss. -/
theorem lossyLogNeg_vacuum_pos {r δ : ℝ} (hr : r ≠ 0) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    0 < lossyLogNeg r δ 0 :=
  (lossyLogNeg_pos_iff hr h0 h1.le le_rfl).mpr (by linarith)

private theorem lossyLogNeg_eq_neg_logb {r δ m : ℝ} (hr : r ≠ 0) (h0 : 0 ≤ δ) (hm : 0 ≤ m)
    (h : δ * (1 + m) ≤ 1) : lossyLogNeg r δ m = -Real.logb 2 (nuMinus r δ m) := by
  have h1 : δ ≤ 1 := by nlinarith [mul_nonneg h0 hm]
  refine max_eq_right (neg_nonneg.mpr ?_)
  exact Real.logb_nonpos (by norm_num) (nuMinus_pos h0 h1 hm).le (nuMinus_le_one hr h0 hm h)

/-- **Strict monotonicity.** Up to the threshold `1 / (1 + m)`, more loss means strictly less
entanglement. For `m = 0` the interval is all of `[0, 1]`. -/
theorem lossyLogNeg_strictAntiOn {r m : ℝ} (hr : r ≠ 0) (hm : 0 ≤ m) :
    StrictAntiOn (fun δ => lossyLogNeg r δ m) (Set.Icc 0 (1 / (1 + m))) := by
  intro d hd e he hde
  have hm1 : (0 : ℝ) < 1 + m := by linarith
  have hd' := (le_div_iff₀ hm1).mp hd.2
  have he' := (le_div_iff₀ hm1).mp he.2
  have hd1 : d ≤ 1 := by nlinarith [mul_nonneg hd.1 hm]
  have he1 : e ≤ 1 := by nlinarith [mul_nonneg he.1 hm]
  have hc := one_lt_cosh_two hr
  have hx0 := nuMinus_pos (r := r) hd.1 hd1 hm
  have hx1 := nuMinus_le_one hr hd.1 hm hd'
  have hfd := nu_factor r m (nuMinus r d m) hd1
  rw [sub_self, zero_mul] at hfd
  have hfe := nu_factor r m (nuMinus r d m) he1
  have key : 0 < (nuMinus r d m) * (Real.cosh (2 * r) - 1) * (2 + 2 * m) +
      (1 - nuMinus r d m) * (Real.cosh (2 * r) * (2 * m + 1) - 1) := by
    have h3 : 0 ≤ Real.cosh (2 * r) * (2 * m + 1) - 1 := by nlinarith
    have h4 := mul_pos (mul_pos hx0 (sub_pos.mpr hc)) (show 0 < 2 + 2 * m by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) h3]
  have hlt : nuMinus r d m < nuMinus r e m := by
    refine lt_nuMinus_of (hx1.trans (one_le_nuPlus he.1 he1 hm)) ?_
    rw [hfe]
    have := mul_pos (sub_pos.mpr hde) key
    linear_combination this + hfd
  change lossyLogNeg r e m < lossyLogNeg r d m
  rw [lossyLogNeg_eq_neg_logb hr hd.1 hm hd', lossyLogNeg_eq_neg_logb hr he.1 hm he']
  exact neg_lt_neg (Real.logb_lt_logb (by norm_num) hx0 hlt)

/-! ## The ceiling at strong squeezing -/

/-- **Ceiling.** Below the threshold, no amount of squeezing gives more logarithmic negativity
than `log₂ ((2 - δ) / (δ (2 m + 1)))`. For `m = 0` this is `log₂ ((2 - δ) / δ)`. -/
theorem lossyLogNeg_lt_ceiling {r δ m : ℝ} (hr : r ≠ 0) (h0 : 0 < δ) (hm : 0 ≤ m)
    (h : δ * (1 + m) < 1) :
    lossyLogNeg r δ m < Real.logb 2 ((2 - δ) / (δ * (2 * m + 1))) := by
  have h1 : δ < 1 := by nlinarith [mul_nonneg h0.le hm]
  have h2 : 0 < 2 - δ := by linarith
  have hw : 0 < δ * (2 * m + 1) := by positivity
  rw [lossyLogNeg_eq_neg_logb hr h0.le hm h.le, ← inv_div, Real.logb_inv]
  refine neg_lt_neg (Real.logb_lt_logb (by norm_num) (by positivity) ?_)
  set x := δ * (2 * m + 1) / (2 - δ) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one h2]; linarith
  have hxe : (2 - δ) * x = δ * (2 * m + 1) := by rw [hx]; field_simp
  refine lt_nuMinus_of (hx1.le.trans (one_le_nuPlus h0.le h1.le hm)) ?_
  rw [nu_factor r m x h1.le, ← hxe]
  have := mul_pos (sub_pos.mpr h1) (mul_pos (sub_pos.mpr hx1) (show 0 < 1 + x by linarith))
  linear_combination this

private theorem tendsto_cosh_two : Tendsto (fun r : ℝ => Real.cosh (2 * r)) atTop atTop := by
  refine tendsto_atTop_mono (fun r => ?_) tendsto_id
  have h := Real.add_one_le_exp (2 * r)
  have h' := Real.exp_pos (-(2 * r))
  rw [Real.cosh_eq, id]
  by_cases hr : 0 ≤ r
  · nlinarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * r by linarith)]
  · linarith [Real.exp_pos (2 * r)]

private theorem tendsto_nuMinus {δ m : ℝ} (h0 : 0 < δ) (hm : 0 ≤ m) (h : δ * (1 + m) ≤ 1) :
    Tendsto (fun r => nuMinus r δ m) atTop (𝓝 (δ * (2 * m + 1) / (2 - δ))) := by
  have h1 : δ ≤ 1 := by nlinarith [mul_nonneg h0.le hm]
  have h2 : 0 < 2 - δ := by linarith
  set x := δ * (2 * m + 1) / (2 - δ) with hx
  have hxe : (2 - δ) * x = δ * (2 * m + 1) := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one h2]; linarith
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    refine ha.trans_le ?_
    have hp := one_lt_nuPlus hr.ne' h0.le h1 hm
    by_contra hn
    have hf := nu_factor r m x h1
    rw [← hxe] at hf
    have h3 := mul_pos (sub_pos.mpr (not_le.mp hn)) (show 0 < nuPlus r δ m - x by linarith)
    have h4 := mul_nonneg (sub_nonneg.mpr h1)
      (mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 1 + x by linarith))
    nlinarith
  · have hneg : δ * (2 * m + 1) - (2 - δ) * a < 0 := by rw [← hxe]; nlinarith
    have ht := tendsto_atBot_add_const_left atTop (a ^ 2 + (1 - δ) - δ * (2 * m + 1) * a)
      (tendsto_cosh_two.atTop_mul_const_of_neg hneg)
    filter_upwards [ht.eventually_lt_atBot 0] with r hr
    exact nuMinus_lt_of (by rw [nu_factor r m a h1]; exact hr)

/-- **The ceiling is sharp**: it is the limit of infinite squeezing. -/
theorem tendsto_lossyLogNeg_ceiling {δ m : ℝ} (h0 : 0 < δ) (hm : 0 ≤ m)
    (h : δ * (1 + m) ≤ 1) :
    Tendsto (fun r => lossyLogNeg r δ m) atTop
      (𝓝 (Real.logb 2 ((2 - δ) / (δ * (2 * m + 1))))) := by
  have h1 : δ ≤ 1 := by nlinarith [mul_nonneg h0.le hm]
  have h2 : 0 < 2 - δ := by linarith
  have hx0 : 0 < δ * (2 * m + 1) / (2 - δ) := by positivity
  have ht := ((tendsto_nuMinus h0 hm h).log hx0.ne').div_const (Real.log 2) |>.neg
  rw [← inv_div, Real.logb_inv]
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [lossyLogNeg_eq_neg_logb hr.ne' h0.le hm h]
  rfl

/-! ## Closed form for an environment in its vacuum -/

/-- **Closed form for `m = 0`**, in terms of the mean occupation `n = sinh² r` of either mode
before the loss. -/
theorem lossyLogNeg_vacuum_eq {r δ : ℝ} (hr : r ≠ 0) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    lossyLogNeg r δ 0 = -Real.logb 2 (1 + (2 - δ) * Real.sinh r ^ 2 -
      √(((2 - δ) * Real.sinh r ^ 2) ^ 2 + 4 * (1 - δ) * Real.sinh r ^ 2)) := by
  rw [lossyLogNeg_eq_neg_logb hr h0 le_rfl (by linarith)]
  have hs : √(1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hc : Real.cosh (2 * r) = 1 + 2 * Real.sinh r ^ 2 := by
    rw [Real.cosh_two_mul, Real.cosh_sq]; ring
  have hC : pairCorr r δ ^ 2 = (1 - δ) * ((1 + 2 * Real.sinh r ^ 2) ^ 2 - 1) := by
    rw [pairCorr, mul_pow, hs, ← hc, Real.cosh_sq (2 * r)]; ring
  have hD : (outVar r δ 0 - Real.cosh (2 * r)) ^ 2 + 4 * pairCorr r δ ^ 2 =
      2 ^ 2 * (((2 - δ) * Real.sinh r ^ 2) ^ 2 + 4 * (1 - δ) * Real.sinh r ^ 2) := by
    rw [hC, outVar, hc]; ring
  rw [nuMinus, hD, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), outVar, hc]
  congr 2
  ring

private theorem nuMinus_zero {r : ℝ} (hr : 0 ≤ r) (m : ℝ) :
    nuMinus r 0 m = Real.exp (-(2 * r)) := by
  have hs : 0 ≤ Real.sinh (2 * r) := Real.sinh_nonneg_iff.mpr (by linarith)
  have hD : (outVar r 0 m - Real.cosh (2 * r)) ^ 2 + 4 * pairCorr r 0 ^ 2 =
      (2 * Real.sinh (2 * r)) ^ 2 := by
    simp [outVar, pairCorr]; ring
  rw [nuMinus, hD, Real.sqrt_sq (by linarith), outVar, ← Real.cosh_sub_sinh]
  ring

/-- Without loss the logarithmic negativity is `2 r` in natural units. -/
theorem lossyLogNeg_lossless {r : ℝ} (hr : 0 ≤ r) (m : ℝ) :
    lossyLogNeg r 0 m = 2 * r / Real.log 2 := by
  rw [lossyLogNeg, nuMinus_zero hr, Real.logb, Real.log_exp, neg_div, neg_neg]
  exact max_eq_right (div_nonneg (by linarith) (Real.log_nonneg (by norm_num)))

/-! ## First order in the loss -/

private theorem hasDerivAt_nuMinus {r : ℝ} (hr : 0 < r) (m : ℝ) :
    HasDerivAt (fun δ => nuMinus r δ m) ((2 * m + 1 - Real.exp (-(2 * r))) / 2) 0 := by
  have hs : 0 < Real.sinh (2 * r) := Real.sinh_pos_iff.mpr (by linarith)
  set c := Real.cosh (2 * r) with hc
  set s := Real.sinh (2 * r) with hsdef
  have hl : HasDerivAt (fun δ : ℝ => 1 - δ) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
  have hA : HasDerivAt (fun δ : ℝ => (1 - δ) * c + δ * (2 * m + 1)) (-1 * c + 1 * (2 * m + 1)) 0 :=
    (hl.mul_const c).add ((hasDerivAt_id (0 : ℝ)).mul_const (2 * m + 1))
  have hD : HasDerivAt (fun δ : ℝ => ((1 - δ) * c + δ * (2 * m + 1) - c) ^ 2 +
      4 * ((1 - δ) * s ^ 2)) (-(4 * s ^ 2)) 0 :=
    (((hA.sub_const c).pow 2).add ((hl.mul_const (s ^ 2)).const_mul 4)).congr_deriv (by
      simp)
  have hD0 : ((1 - (0 : ℝ)) * c + 0 * (2 * m + 1) - c) ^ 2 + 4 * ((1 - 0) * s ^ 2) =
      (2 * s) ^ 2 := by ring
  have hq := hD.sqrt (by rw [hD0]; positivity)
  rw [hD0, Real.sqrt_sq (by positivity)] at hq
  refine ((((hA.add_const c).sub hq).div_const 2).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [← Real.cosh_sub_sinh, ← hc, ← hsdef]
    field_simp
    ring
  · filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)] with δ hδ
    have : √(1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
    simp only [nuMinus, outVar, pairCorr, mul_pow, this]
    rfl

/-- **First order fractional loss of entanglement**, for any environment. At `δ = 0` the slope of
`(E₀ - E) / E₀` is `((2 m + 1) L - 1) / (2 log L)` with `L = exp (2 r)`. -/
theorem hasDerivAt_fractionalLoss {r : ℝ} (hr : 0 < r) (m : ℝ) :
    HasDerivAt (fun δ => (lossyLogNeg r 0 m - lossyLogNeg r δ m) / lossyLogNeg r 0 m)
      (((2 * m + 1) * Real.exp (2 * r) - 1) / (2 * (2 * r))) 0 := by
  have hn := hasDerivAt_nuMinus hr m
  have hz := nuMinus_zero hr.le m
  have he := Real.exp_pos (-(2 * r))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hE : HasDerivAt (fun δ => lossyLogNeg r δ m)
      (-((2 * m + 1 - Real.exp (-(2 * r))) / 2 / Real.exp (-(2 * r)) / Real.log 2)) 0 := by
    have h1 := ((hn.log (by rw [hz]; exact he.ne')).div_const (Real.log 2)).neg
    rw [hz] at h1
    refine h1.congr_of_eventuallyEq ?_
    have hlt : nuMinus r 0 m < 1 := by rw [hz]; exact Real.exp_lt_one_iff.mpr (by linarith)
    have hgt : 0 < nuMinus r 0 m := by rw [hz]; exact he
    filter_upwards [hn.continuousAt.eventually (eventually_lt_nhds hlt),
      hn.continuousAt.eventually (eventually_gt_nhds hgt)] with δ ha hb
    exact max_eq_right (neg_nonneg.mpr (Real.logb_nonpos (by norm_num) hb.le ha.le))
  refine ((hE.const_sub (lossyLogNeg r 0 m)).div_const (lossyLogNeg r 0 m)).congr_deriv ?_
  rw [lossyLogNeg_lossless hr.le, Real.exp_neg]
  have := Real.exp_pos (2 * r)
  field_simp

/-! ## The Hawking pair -/

/-- Squeezing of a Hawking pair at frequency `ω` and temperature `T`, fixed by
`exp (-2 r) = tanh (ω / (4 T))`; see `exp_neg_two_hawkingSqueezing`. -/
def hawkingSqueezing (ω T : ℝ) : ℝ := -(Real.log (Real.tanh (ω / (4 * T))) / 2)

private theorem tanh_mem {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x ∧ Real.tanh x < 1 :=
  ⟨by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x),
    Real.tanh_lt_one x⟩

private theorem tanh_eq_exp (x : ℝ) :
    Real.tanh x = (Real.exp x ^ 2 - 1) / (Real.exp x ^ 2 + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  field_simp

private theorem quarter_pos {ω T : ℝ} (hω : 0 < ω) (hT : 0 < T) : 0 < ω / (4 * T) := by
  positivity

/-- Defining relation of the squeezing. -/
theorem exp_neg_two_hawkingSqueezing {ω T : ℝ} (hω : 0 < ω) (hT : 0 < T) :
    Real.exp (-(2 * hawkingSqueezing ω T)) = Real.tanh (ω / (4 * T)) := by
  rw [hawkingSqueezing, show -(2 * -(Real.log (Real.tanh (ω / (4 * T))) / 2)) =
    Real.log (Real.tanh (ω / (4 * T))) by ring, Real.exp_log (tanh_mem (quarter_pos hω hT)).1]

/-- The squeezing of a Hawking pair is positive at every positive frequency. -/
theorem hawkingSqueezing_pos {ω T : ℝ} (hω : 0 < ω) (hT : 0 < T) : 0 < hawkingSqueezing ω T := by
  have h := tanh_mem (quarter_pos hω hT)
  have := Real.log_neg h.1 h.2
  unfold hawkingSqueezing; linarith

/-- **Planck spectrum.** The mean occupation `sinh² r` of each mode of the pair is
`1 / (exp (ω / T) - 1)`. -/
theorem sinh_sq_hawkingSqueezing {ω T : ℝ} (hω : 0 < ω) (hT : 0 < T) :
    Real.sinh (hawkingSqueezing ω T) ^ 2 = 1 / (Real.exp (ω / T) - 1) := by
  have hxp : 0 < ω / (4 * T) := quarter_pos hω hT
  have ht := exp_neg_two_hawkingSqueezing hω hT
  have h1 : Real.sinh (hawkingSqueezing ω T) ^ 2 =
      (Real.cosh (2 * hawkingSqueezing ω T) - 1) / 2 := by
    rw [Real.cosh_two_mul, Real.cosh_sq]; ring
  have h2 : Real.exp (ω / T) = (Real.exp (ω / (4 * T)) ^ 2) ^ 2 := by
    rw [← pow_mul, ← Real.exp_natCast_mul]; congr 1; push_cast; field_simp
  have h3 : Real.exp (2 * hawkingSqueezing ω T) = (Real.tanh (ω / (4 * T)))⁻¹ := by
    rw [← ht, Real.exp_neg, inv_inv]
  have hE : 1 < Real.exp (ω / (4 * T)) := Real.one_lt_exp_iff.mpr hxp
  have hq : 1 < Real.exp (ω / (4 * T)) ^ 2 := by nlinarith
  rw [h1, Real.cosh_eq, ht, h3, h2, tanh_eq_exp]
  generalize Real.exp (ω / (4 * T)) ^ 2 = q at hq ⊢
  have h5 : q - 1 ≠ 0 := by linarith
  have h6 : q + 1 ≠ 0 := by linarith
  have h7 : q ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

/-- **Lossless Hawking pair**: `E₀ = log₂ coth (ω / (4 T))`. -/
theorem hawking_lossyLogNeg_lossless {ω T : ℝ} (hω : 0 < ω) (hT : 0 < T) (m : ℝ) :
    lossyLogNeg (hawkingSqueezing ω T) 0 m = Real.logb 2 (Real.tanh (ω / (4 * T)))⁻¹ := by
  rw [lossyLogNeg_lossless (hawkingSqueezing_pos hω hT).le, Real.logb_inv, Real.logb,
    hawkingSqueezing]
  ring

/-- **Hawking pair with loss into the vacuum**, in terms of the Planck occupation `n`. -/
theorem hawking_lossyLogNeg_eq {ω T δ : ℝ} (hω : 0 < ω) (hT : 0 < T) (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) :
    lossyLogNeg (hawkingSqueezing ω T) δ 0 =
      -Real.logb 2 (1 + (2 - δ) * (1 / (Real.exp (ω / T) - 1)) -
        √(((2 - δ) * (1 / (Real.exp (ω / T) - 1))) ^ 2 +
          4 * (1 - δ) * (1 / (Real.exp (ω / T) - 1)))) := by
  rw [lossyLogNeg_vacuum_eq (hawkingSqueezing_pos hω hT).ne' h0 h1,
    sinh_sq_hawkingSqueezing hω hT]

/-- Slope in `δ` of the fractional entanglement loss of a Hawking pair, as a function of
`L = coth (ω / (4 T))`. -/
def lossFactor (L : ℝ) : ℝ := (L - 1) / (2 * Real.log L)

/-- **First order law for a Hawking pair**: `(E₀ - E) / E₀ = δ (L - 1) / (2 log L) + o(δ)` with
`L = coth (ω / (4 T))`, for an environment in its vacuum. -/
theorem hasDerivAt_hawking_fractionalLoss {ω T : ℝ} (hω : 0 < ω) (hT : 0 < T) :
    HasDerivAt (fun δ => (lossyLogNeg (hawkingSqueezing ω T) 0 0 -
        lossyLogNeg (hawkingSqueezing ω T) δ 0) / lossyLogNeg (hawkingSqueezing ω T) 0 0)
      (lossFactor (Real.tanh (ω / (4 * T)))⁻¹) 0 := by
  refine (hasDerivAt_fractionalLoss (hawkingSqueezing_pos hω hT) 0).congr_deriv ?_
  have h := exp_neg_two_hawkingSqueezing hω hT
  rw [lossFactor, ← h, ← Real.exp_neg, neg_neg, Real.log_exp]
  ring

/-- The slope always exceeds `1 / 2`: the estimate `δ / 2` is strictly too small at every
positive frequency. -/
theorem half_lt_lossFactor {L : ℝ} (hL : 1 < L) : 1 / 2 < lossFactor L := by
  have h1 := Real.log_pos hL
  have h2 := Real.log_lt_sub_one_of_pos (by linarith) hL.ne'
  rw [lossFactor, div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- Lower bound that forces the slope to diverge for `L → ∞`. -/
theorem sqrt_le_lossFactor {L : ℝ} (hL : 1 < L) : (√L + 1) / 4 ≤ lossFactor L := by
  have hs : 1 < √L := Real.lt_sqrt_of_sq_lt (by simpa using hL)
  have h1 := Real.log_pos hL
  have hsq := Real.sq_sqrt (show 0 ≤ L by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < √L by linarith)
  have h3 : Real.log √L = Real.log L / 2 := Real.log_sqrt (by linarith)
  rw [lossFactor, div_le_div_iff₀ (by norm_num) (by linarith)]
  nlinarith

private theorem one_lt_coth {x : ℝ} (hx : 0 < x) : 1 < (Real.tanh x)⁻¹ :=
  (one_lt_inv₀ (tanh_mem hx).1).mpr (tanh_mem hx).2

/-- **High frequency.** For `ω / T → ∞` the slope tends to `1 / 2`. -/
theorem tendsto_lossFactor_atTop :
    Tendsto (fun x : ℝ => lossFactor (Real.tanh (x / 4))⁻¹) atTop (𝓝 (1 / 2)) := by
  have ht : Tendsto (fun x : ℝ => (Real.tanh (x / 4))⁻¹) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hE : Tendsto (fun x : ℝ => Real.exp (x / 4) ^ 2 + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop two_ne_zero).comp
          (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num))))
      have h := ((hE.inv_tendsto_atTop.const_mul 2).const_sub 1).inv₀ (by norm_num)
      rw [mul_zero, sub_zero, inv_one] at h
      refine h.congr fun x => ?_
      rw [tanh_eq_exp]
      congr 1
      simp only [Pi.inv_apply]
      field_simp
      ring
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact (one_lt_coth (by positivity)).ne'
  have hs := (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_log one_ne_zero))
  have h2 : Tendsto lossFactor (𝓝[≠] 1) (𝓝 (1 / 2)) := by
    have h := (hs.inv₀ (by norm_num)).div_const 2
    norm_num at h
    refine h.congr fun L => ?_
    simp only [slope_def_field, Real.log_one, sub_zero, inv_div, lossFactor]
    rw [div_div, mul_comm]
  exact h2.comp ht

/-- **Low frequency.** For `ω / T → 0` the slope diverges: soft pairs are the most fragile. -/
theorem tendsto_lossFactor_zero :
    Tendsto (fun x : ℝ => lossFactor (Real.tanh (x / 4))⁻¹) (𝓝[>] 0) atTop := by
  have ht : Tendsto (fun x : ℝ => (Real.tanh (x / 4))⁻¹) (𝓝[>] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have : Continuous fun x : ℝ => Real.tanh (x / 4) := by
        simp only [Real.tanh_eq_sinh_div_cosh]
        exact (by fun_prop : Continuous fun x : ℝ => Real.sinh (x / 4)).div (by fun_prop)
          fun x => (Real.cosh_pos _).ne'
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (tanh_mem (div_pos hx (by norm_num))).1
  have hq : Tendsto (fun L : ℝ => (√L + 1) / 4) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ Real.tendsto_sqrt_atTop).atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' _ ?_ (hq.comp ht)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact sqrt_le_lossFactor (one_lt_coth (div_pos hx (by norm_num)))

/-- **Value at `ω = T`**: the slope lies between `1.09` and `1.11`, more than twice `1 / 2`. -/
theorem lossFactor_at_temperature :
    1.09 < lossFactor (Real.tanh (1 / 4))⁻¹ ∧ lossFactor (Real.tanh (1 / 4))⁻¹ < 1.11 := by
  set q := Real.exp (1 / 4) ^ 2 with hq
  have hqq : q ^ 2 = Real.exp 1 := by
    rw [hq, ← pow_mul, ← Real.exp_natCast_mul]; norm_num
  have hq0 : 0 < q := by positivity
  have ha := Real.exp_one_gt_d9
  have hb := Real.exp_one_lt_d9
  have hq1 : 1.6486 < q := by nlinarith
  have hq2 : q < 1.6488 := by nlinarith
  have hL : (Real.tanh (1 / 4))⁻¹ = (q + 1) / (q - 1) := by rw [tanh_eq_exp, inv_div]
  rw [hL]
  obtain ⟨L, hLd⟩ : ∃ L, L = (q + 1) / (q - 1) := ⟨_, rfl⟩
  rw [← hLd]
  have hL1 : 4.082 < L := by rw [hLd, lt_div_iff₀ (by linarith)]; linarith
  have hL2 : L < 4.084 := by rw [hLd, div_lt_iff₀ (by linarith)]; linarith
  have hl : Real.log L = 2 * Real.log 2 + Real.log (L / 4) := by
    rw [Real.log_div (by linarith) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have hu := Real.log_le_sub_one_of_pos (show 0 < L / 4 by linarith)
  have hd := Real.one_sub_inv_le_log_of_pos (show 0 < L / 4 by linarith)
  have hi : (L / 4)⁻¹ < 0.98 := by
    rw [inv_div, div_lt_iff₀ (by linarith)]; linarith
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have hpos : 0 < 2 * Real.log L := by rw [hl]; linarith
  rw [lossFactor, lt_div_iff₀ hpos, div_lt_iff₀ hpos]
  constructor <;> linarith

end

end SKEFTHawking.LossyPairEntanglement
