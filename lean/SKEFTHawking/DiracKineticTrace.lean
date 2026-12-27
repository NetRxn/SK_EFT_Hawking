import SKEFTHawking.PauliMatrices
import SKEFTHawking.MatrixHeatTrace
import SKEFTHawking.ProperTimeExpansion

/-!
# The Dirac kinetic density from the trace of the squared operator

`ProperTimeExpansion.diracKinDensity` is the `K_ij K^ij` coefficient of the heat trace of the
squared operator `−∂_τ² + H² ± ∂_τ H` with `H = D̸₃ g(D̸₃²)` and `q g(q)² = q + ε q^k`. This
module derives it from the spinor trace on a flat spatial slice with metric `g_ij(τ)`,
`ġ_ij = A_ij` symmetric and traceless, at fixed momentum `p`.

- `diracH_sq`, `hasDerivAt_potential`: `H²` is the multiple `F(q) = q g(q)²` of the identity,
  and its rate of change is `F′(q) q̇`, with `q̇ = −p·A p`;
- `hasDerivAt_diracH`, `trace_diracHDot_sq`, `trace_diracHDot`: the matrix part of the
  perturbation is `±Ḣ`; the trace of its square is computed from the Pauli algebra, and its own
  trace vanishes, so there is no cross term with the potential;
- `secondOrderResponse_tendsto_traceDensity`: the two-derivative response of the heat trace to
  these two perturbations (`MatrixHeatTrace.secondOrderResponse`) is `traceDensity`;
- `sphereAvg_traceDensity`: its average over the directions of `p` is
  `2 · kineticBracket · tr A²`, from `⟨n·M n⟩ = tr M / 3` and `⟨(n·A n)²⟩ = (2/15) tr A²`;
- `diracKinDensity_eq_integral`, `diracKinDensity_mul_trace`: the integral over `q = p²` of the
  heat weight times that average is `diracKinDensity · tr A²`.

## Scope

Four inputs are not formalized:

- the squared Dirac operator on a homogeneous metric of constant volume is
  `−∂_τ² + H² ± ∂_τ H` at fixed momentum, with the frame transported so that
  `Ṗ = −½ A P` at `g_ij = δ_ij`: the spin-connection terms are proportional to `tr A` or to the
  antisymmetric part of the frame rate, and both vanish;
- the second-order term of the heat trace is the double integral of `MatrixHeatTrace` (the
  Duhamel formula);
- the terms of zeroth order in time derivatives, including those from the second-order variation
  of `F(q)`, are the trace for the instantaneous metric. They do not vanish at fixed `p`; after
  the momentum integral they do not depend on a metric of unit determinant, by a linear change of
  the momentum variable;
- the gradient and kinetic coefficients agree at `ε = 0`, which is Lorentz invariance of the
  `ε = 0` operator. This fixes the relative normalization: `36 s^(1/2) / Γ(5/2)` makes the
  kinetic density equal to `3 − 2 = 1` at `ε = 0`, the value of the gradient density there.

The matrix-potential heat kernel is Salcedo, arXiv:hep-th/0409140, Eqs. (2.21) and
(2.23)–(2.27). The application to a Dirac field with a higher-derivative spatial operator is this
project's own calculation.
-/

namespace SKEFTHawking.DiracKineticTrace

open MeasureTheory Set Real Matrix

/-- `σ · v`. -/
def slash (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (v 0 : ℂ) • σ_x + (v 1 : ℂ) • σ_y + (v 2 : ℂ) • σ_z

theorem slash_mul_self (v : Fin 3 → ℝ) :
    slash v * slash v = ((v ⬝ᵥ v : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slash, σ_x, σ_y, σ_z, Matrix.mul_apply, Fin.sum_univ_two, dotProduct,
      Fin.sum_univ_three] <;> ring_nf <;> simp [Complex.I_sq]

theorem trace_slash_mul (v w : Fin 3 → ℝ) :
    (slash v * slash w).trace = ((2 * (v ⬝ᵥ w) : ℝ) : ℂ) := by
  simp [slash, σ_x, σ_y, σ_z, Fin.sum_univ_two, dotProduct, Fin.sum_univ_three,
    Matrix.trace]
  ring_nf
  simp [Complex.I_sq]

/-- The spatial Dirac operator with dispersion function `g` at momentum `v` in the local
frame: `σ·v g(v²)`. -/
def diracH (g : ℝ → ℝ) (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((g (v ⬝ᵥ v) : ℝ) : ℂ) • slash v

/-- `H² = F(q)` with `F(q) = q g(q)²`, a multiple of the identity. -/
theorem diracH_sq (g : ℝ → ℝ) (v : Fin 3 → ℝ) :
    diracH g v * diracH g v
      = (((v ⬝ᵥ v) * g (v ⬝ᵥ v) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  unfold diracH
  rw [smul_mul_smul_comm, slash_mul_self, smul_smul]
  congr 1
  push_cast
  ring

/-- Time derivative of `q = g^{ij} p_i p_j` for `ġ_ij = A` at `g_ij = δ_ij`. -/
def qDot (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) : ℝ := -(p ⬝ᵥ A *ᵥ p)

/-- Time derivative of `diracH g` along the metric path, with `g'` the value of the derivative
of `g` at `q = p²`. -/
noncomputable def diracHDot (g0 g1 : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((g1 * qDot A p : ℝ) : ℂ) • slash p + ((g0 : ℝ) : ℂ) • slash (-(1 / 2 : ℝ) • A *ᵥ p)

/-- Along a path of frame components with `Ṗ = −½ A p` the derivative of `P²` is `qDot`. -/
theorem hasDerivAt_normSq {A : Matrix (Fin 3) (Fin 3) ℝ} {P : ℝ → Fin 3 → ℝ} {τ : ℝ}
    (hP : HasDerivAt P (-(1 / 2 : ℝ) • A *ᵥ P τ) τ) :
    HasDerivAt (fun t => P t ⬝ᵥ P t) (qDot A (P τ)) τ := by
  have h := fun i => hasDerivAt_pi.mp hP i
  have hs := ((h 0).mul (h 0)).add ((h 1).mul (h 1)) |>.add ((h 2).mul (h 2))
  have e : (fun t => P t ⬝ᵥ P t) = fun t => P t 0 * P t 0 + P t 1 * P t 1 + P t 2 * P t 2 := by
    funext t; simp [dotProduct, Fin.sum_univ_three]
  rw [e]
  refine hs.congr_deriv ?_
  simp only [qDot, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  ring

/-- `diracHDot` is the entrywise derivative of `diracH` along the path. -/
theorem hasDerivAt_diracH {A : Matrix (Fin 3) (Fin 3) ℝ} {P : ℝ → Fin 3 → ℝ} {τ g1 : ℝ}
    {g : ℝ → ℝ} (hP : HasDerivAt P (-(1 / 2 : ℝ) • A *ᵥ P τ) τ)
    (hg : HasDerivAt g g1 (P τ ⬝ᵥ P τ)) (i j : Fin 2) :
    HasDerivAt (fun t => diracH g (P t) i j)
      (diracHDot (g (P τ ⬝ᵥ P τ)) g1 A (P τ) i j) τ := by
  have hG : HasDerivAt (fun t => ((g (P t ⬝ᵥ P t) : ℝ) : ℂ)) ((g1 * qDot A (P τ) : ℝ) : ℂ) τ :=
    (hg.comp τ (hasDerivAt_normSq hP)).ofReal_comp
  have h := fun i => (hasDerivAt_pi.mp hP i).ofReal_comp
  have hs := (((h 0).mul_const (σ_x i j)).add ((h 1).mul_const (σ_y i j))).add
    ((h 2).mul_const (σ_z i j))
  have hm := hG.mul hs
  have e : (fun t => diracH g (P t) i j) = fun t => ((g (P t ⬝ᵥ P t) : ℝ) : ℂ)
      * ((P t 0 : ℂ) * σ_x i j + (P t 1 : ℂ) * σ_y i j + (P t 2 : ℂ) * σ_z i j) := by
    funext t; simp [diracH, slash]
  rw [e]
  refine hm.congr_deriv ?_
  simp [diracHDot, slash]
  ring

/-- The potential `F(q) = q g(q)²` changes at the rate `F′(q) q̇` along the metric path. -/
theorem hasDerivAt_potential {A : Matrix (Fin 3) (Fin 3) ℝ} {P : ℝ → Fin 3 → ℝ} {τ g1 : ℝ}
    {g : ℝ → ℝ} (hP : HasDerivAt P (-(1 / 2 : ℝ) • A *ᵥ P τ) τ)
    (hg : HasDerivAt g g1 (P τ ⬝ᵥ P τ)) :
    HasDerivAt (fun t => (P t ⬝ᵥ P t) * g (P t ⬝ᵥ P t) ^ 2)
      ((g (P τ ⬝ᵥ P τ) ^ 2 + 2 * (P τ ⬝ᵥ P τ) * (g (P τ ⬝ᵥ P τ) * g1)) * qDot A (P τ)) τ := by
  have hq := hasDerivAt_normSq hP
  have hG : HasDerivAt (fun t => g (P t ⬝ᵥ P t)) (g1 * qDot A (P τ)) τ := hg.comp τ hq
  exact (hq.mul (hG.pow 2)).congr_deriv (by simp; ring)

theorem trace_slash (v : Fin 3 → ℝ) : (slash v).trace = 0 := by
  simp [slash, σ_x_trace, σ_y_trace, σ_z_trace, Matrix.trace_add, Matrix.trace_smul]

/-- The matrix perturbation is traceless, so it has no cross term with the potential. -/
theorem trace_diracHDot (g0 g1 : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) :
    (diracHDot g0 g1 A p).trace = 0 := by
  simp [diracHDot, Matrix.trace_add, Matrix.trace_smul, trace_slash]

/-- `tr Ḣ² = g²|Ap|²/2 + 2 (g g′ + q g′²) q̇²`. -/
theorem trace_diracHDot_sq (g0 g1 : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) :
    (diracHDot g0 g1 A p * diracHDot g0 g1 A p).trace
      = ((g0 ^ 2 / 2 * (A *ᵥ p ⬝ᵥ A *ᵥ p)
          + 2 * (g0 * g1 + (p ⬝ᵥ p) * g1 ^ 2) * qDot A p ^ 2 : ℝ) : ℂ) := by
  unfold diracHDot
  simp only [add_mul, mul_add, smul_mul_smul_comm, Matrix.trace_add, Matrix.trace_smul,
    trace_slash_mul, smul_eq_mul, dotProduct_smul, smul_dotProduct]
  rw [dotProduct_comm (A *ᵥ p) p]
  have h : p ⬝ᵥ A *ᵥ p = -qDot A p := by simp [qDot]
  rw [h]
  push_cast
  ring

/-! ## Angular averages -/

/-- Average over the unit sphere in the coordinates `(c, φ)`, `c = cos θ`, whose area element
is `dc dφ`. -/
noncomputable def sphereAvg (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  (4 * π)⁻¹ * ∫ c in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..2 * π,
    f ![√(1 - c ^ 2) * cos φ, √(1 - c ^ 2) * sin φ, c]

private theorem trig_quadratic (a b d e f k : ℝ) :
    ∫ φ in (0 : ℝ)..2 * π, (a * cos φ ^ 2 + b * (cos φ * sin φ) + d * sin φ ^ 2
      + e * cos φ + f * sin φ + k) = π * (a + d + 2 * k) := by
  have h : ∀ φ ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt
      (fun φ : ℝ => a * ((φ + sin φ * cos φ) / 2) + b * (sin φ ^ 2 / 2)
        + d * ((φ - sin φ * cos φ) / 2) + e * sin φ - f * cos φ + k * φ)
      (a * cos φ ^ 2 + b * (cos φ * sin φ) + d * sin φ ^ 2 + e * cos φ + f * sin φ + k) φ := by
    intro φ _
    have hs := hasDerivAt_sin φ
    have hc := hasDerivAt_cos φ
    have hsc := hs.mul hc
    have hi := hasDerivAt_id φ
    have := (((((((hi.add hsc).div_const 2).const_mul a).add
      (((hs.pow 2).div_const 2).const_mul b)).add
      (((hi.sub hsc).div_const 2).const_mul d)).add (hs.const_mul e)).sub
      (hc.const_mul f)).add (hi.const_mul k)
    refine this.congr_deriv ?_
    have h1 := sin_sq_add_cos_sq φ
    push_cast
    linear_combination (-(a / 2) - d / 2) * h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp
  ring

private theorem trig_quartic (a b d e f k : ℝ) :
    ∫ φ in (0 : ℝ)..2 * π, (a * cos φ ^ 2 + b * (cos φ * sin φ) + d * sin φ ^ 2
      + e * cos φ + f * sin φ + k) ^ 2
      = π * ((3 * a ^ 2 + 3 * d ^ 2 + 2 * a * d + b ^ 2) / 4 + e ^ 2 + f ^ 2
          + 2 * k * (a + d) + 2 * k ^ 2) := by
  have h : ∀ φ ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt
      (fun φ : ℝ => a ^ 2 * (3 / 8 * φ + (sin φ * cos φ ^ 3) / 4 + 3 / 8 * (sin φ * cos φ))
        + d ^ 2 * (3 / 8 * φ - (sin φ ^ 3 * cos φ) / 4 - 3 / 8 * (sin φ * cos φ))
        + (b ^ 2 + 2 * a * d) * ((φ - sin φ * cos φ ^ 3 + sin φ ^ 3 * cos φ) / 8)
        - 2 * a * b * (cos φ ^ 4 / 4) + 2 * b * d * (sin φ ^ 4 / 4)
        + 2 * a * e * (sin φ - sin φ ^ 3 / 3) - (2 * a * f + 2 * b * e) * (cos φ ^ 3 / 3)
        + (2 * b * f + 2 * d * e) * (sin φ ^ 3 / 3) + 2 * d * f * (cos φ ^ 3 / 3 - cos φ)
        + (e ^ 2 + 2 * a * k) * ((φ + sin φ * cos φ) / 2)
        + (2 * e * f + 2 * b * k) * (sin φ ^ 2 / 2)
        + (f ^ 2 + 2 * d * k) * ((φ - sin φ * cos φ) / 2)
        + 2 * e * k * sin φ - 2 * f * k * cos φ + k ^ 2 * φ)
      ((a * cos φ ^ 2 + b * (cos φ * sin φ) + d * sin φ ^ 2
        + e * cos φ + f * sin φ + k) ^ 2) φ := by
    intro φ _
    have hs := hasDerivAt_sin φ
    have hc := hasDerivAt_cos φ
    have hi := hasDerivAt_id φ
    have sc := hs.mul hc
    have sc3 := hs.mul (hc.pow 3)
    have s3c := (hs.pow 3).mul hc
    have := ((hi.const_mul (3 / 8)).add (sc3.div_const 4)).add (sc.const_mul (3 / 8))
      |>.const_mul (a ^ 2)
      |>.add ((((hi.const_mul (3 / 8)).sub (s3c.div_const 4)).sub (sc.const_mul (3 / 8))).const_mul
        (d ^ 2))
      |>.add ((((hi.sub sc3).add s3c).div_const 8).const_mul (b ^ 2 + 2 * a * d))
      |>.sub (((hc.pow 4).div_const 4).const_mul (2 * a * b))
      |>.add (((hs.pow 4).div_const 4).const_mul (2 * b * d))
      |>.add ((hs.sub ((hs.pow 3).div_const 3)).const_mul (2 * a * e))
      |>.sub (((hc.pow 3).div_const 3).const_mul (2 * a * f + 2 * b * e))
      |>.add (((hs.pow 3).div_const 3).const_mul (2 * b * f + 2 * d * e))
      |>.add ((((hc.pow 3).div_const 3).sub hc).const_mul (2 * d * f))
      |>.add (((hi.add sc).div_const 2).const_mul (e ^ 2 + 2 * a * k))
      |>.add (((hs.pow 2).div_const 2).const_mul (2 * e * f + 2 * b * k))
      |>.add (((hi.sub sc).div_const 2).const_mul (f ^ 2 + 2 * d * k))
      |>.add (hs.const_mul (2 * e * k))
      |>.sub (hc.const_mul (2 * f * k))
      |>.add (hi.const_mul (k ^ 2))
    refine this.congr_deriv ?_
    have h1 := sin_sq_add_cos_sq φ
    simp only [Pi.pow_apply]
    push_cast
    linear_combination -(3*cos φ^2*a^2/4 + cos φ^2*a*d/4 + cos φ^2*b^2/8 + 2*cos φ*a*e + sin φ^2*a*d/4 + sin φ^2*b^2/8 + 3*sin φ^2*d^2/4 + 2*sin φ*d*f + 3*a^2/8 + a*d/4 + a*k + b^2/8 + 3*d^2/8 + d*k + e^2/2 + f^2/2) * h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp
  ring

/-- `⟨n·Bn⟩ = tr B / 3`. -/
theorem sphereAvg_quadForm (B : Matrix (Fin 3) (Fin 3) ℝ) :
    sphereAvg (fun n => n ⬝ᵥ B *ᵥ n) = B.trace / 3 := by
  have hin : ∀ c ∈ uIcc (-1 : ℝ) 1, (∫ φ in (0 : ℝ)..2 * π,
      ![√(1 - c ^ 2) * cos φ, √(1 - c ^ 2) * sin φ, c] ⬝ᵥ
        B *ᵥ ![√(1 - c ^ 2) * cos φ, √(1 - c ^ 2) * sin φ, c])
      = π * ((1 - c ^ 2) * (B 0 0 + B 1 1) + 2 * (c ^ 2 * B 2 2)) := by
    intro c hc
    rw [uIcc_of_le (by norm_num)] at hc
    have hr : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := sq_sqrt (by nlinarith [hc.1, hc.2])
    set r := √(1 - c ^ 2)
    rw [← hr, ← show π * (r ^ 2 * B 0 0 + r ^ 2 * B 1 1 + 2 * (c ^ 2 * B 2 2))
      = π * (r ^ 2 * (B 0 0 + B 1 1) + 2 * (c ^ 2 * B 2 2)) by ring,
      ← trig_quadratic _ (r ^ 2 * (B 0 1 + B 1 0)) _ (r * c * (B 0 2 + B 2 0))
        (r * c * (B 1 2 + B 2 1))]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    simp [dotProduct, mulVec, Fin.sum_univ_three]
    ring
  unfold sphereAvg
  rw [intervalIntegral.integral_congr hin]
  have h : ∀ c ∈ uIcc (-1 : ℝ) 1, HasDerivAt
      (fun c : ℝ => π * ((c - c ^ 3 / 3) * (B 0 0 + B 1 1) + 2 * (c ^ 3 / 3 * B 2 2)))
      (π * ((1 - c ^ 2) * (B 0 0 + B 1 1) + 2 * (c ^ 2 * B 2 2))) c := by
    intro c _
    have hi := hasDerivAt_id c
    have h3 := (hasDerivAt_pow 3 c).div_const 3
    exact ((((hi.sub h3).mul_const (B 0 0 + B 1 1)).add
      ((h3.mul_const (B 2 2)).const_mul 2)).const_mul π).congr_deriv (by push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  have := pi_ne_zero
  field_simp
  ring

/-- `⟨(n·An)²⟩ = ((tr A)² + 2 tr A²) / 15` for symmetric `A`. -/
theorem sphereAvg_quadForm_sq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    sphereAvg (fun n => (n ⬝ᵥ A *ᵥ n) ^ 2) = (A.trace ^ 2 + 2 * (A * A).trace) / 15 := by
  have h10 : A 1 0 = A 0 1 := hA.apply 0 1
  have h20 : A 2 0 = A 0 2 := hA.apply 0 2
  have h21 : A 2 1 = A 1 2 := hA.apply 1 2
  have hin : ∀ c ∈ uIcc (-1 : ℝ) 1, (∫ φ in (0 : ℝ)..2 * π,
      (![√(1 - c ^ 2) * cos φ, √(1 - c ^ 2) * sin φ, c] ⬝ᵥ
        A *ᵥ ![√(1 - c ^ 2) * cos φ, √(1 - c ^ 2) * sin φ, c]) ^ 2)
      = π * ((1 - c ^ 2) ^ 2 * ((3 * A 0 0 ^ 2 + 3 * A 1 1 ^ 2 + 2 * A 0 0 * A 1 1
            + 4 * A 0 1 ^ 2) / 4)
          + (1 - c ^ 2) * c ^ 2 * (4 * A 0 2 ^ 2 + 4 * A 1 2 ^ 2 + 2 * A 2 2 * (A 0 0 + A 1 1))
          + 2 * (c ^ 4 * A 2 2 ^ 2)) := by
    intro c hc
    rw [uIcc_of_le (by norm_num)] at hc
    have hr : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := sq_sqrt (by nlinarith [hc.1, hc.2])
    set r := √(1 - c ^ 2)
    rw [← hr]
    have e := trig_quartic (r ^ 2 * A 0 0) (2 * (r ^ 2 * A 0 1)) (r ^ 2 * A 1 1)
      (2 * (r * c * A 0 2)) (2 * (r * c * A 1 2)) (c ^ 2 * A 2 2)
    refine (intervalIntegral.integral_congr fun φ _ => ?_).trans (e.trans (by ring))
    simp [dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
    ring
  unfold sphereAvg
  rw [intervalIntegral.integral_congr hin]
  have h : ∀ c ∈ uIcc (-1 : ℝ) 1, HasDerivAt
      (fun c : ℝ => π * ((c - 2 * (c ^ 3 / 3) + c ^ 5 / 5) * ((3 * A 0 0 ^ 2 + 3 * A 1 1 ^ 2
            + 2 * A 0 0 * A 1 1 + 4 * A 0 1 ^ 2) / 4)
          + (c ^ 3 / 3 - c ^ 5 / 5) * (4 * A 0 2 ^ 2 + 4 * A 1 2 ^ 2
            + 2 * A 2 2 * (A 0 0 + A 1 1))
          + 2 * (c ^ 5 / 5 * A 2 2 ^ 2)))
      (π * ((1 - c ^ 2) ^ 2 * ((3 * A 0 0 ^ 2 + 3 * A 1 1 ^ 2 + 2 * A 0 0 * A 1 1
            + 4 * A 0 1 ^ 2) / 4)
          + (1 - c ^ 2) * c ^ 2 * (4 * A 0 2 ^ 2 + 4 * A 1 2 ^ 2 + 2 * A 2 2 * (A 0 0 + A 1 1))
          + 2 * (c ^ 4 * A 2 2 ^ 2))) c := by
    intro c _
    have hi := hasDerivAt_id c
    have h3 := (hasDerivAt_pow 3 c).div_const 3
    have h5 := (hasDerivAt_pow 5 c).div_const 5
    exact (((((hi.sub (h3.const_mul 2)).add h5).mul_const _).add
      ((h3.sub h5).mul_const _)).add ((h5.mul_const (A 2 2 ^ 2)).const_mul 2) |>.const_mul
        π).congr_deriv (by push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, h10, h20, h21]
  have := pi_ne_zero
  field_simp
  ring

/-! ## The kinetic density -/

/-- Heat-trace density of one sign of `−∂_τ² + H² ± Ḣ` at proper time `s` and momentum `p`, in
units of `(4πs)^(−1/2) e^(−sF)`: `−(s³/12) (F′ q̇)² tr 1 + (s²/2) tr Ḣ²`, with
`F′ = g² + 2 q g g′`. -/
noncomputable def traceDensity (s g0 g1 : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) : ℝ :=
  -(s ^ 3 / 12) * ((g0 ^ 2 + 2 * (p ⬝ᵥ p) * (g0 * g1)) * qDot A p) ^ 2 * 2
    + s ^ 2 / 2 * (g0 ^ 2 / 2 * (A *ᵥ p ⬝ᵥ A *ᵥ p)
        + 2 * (g0 * g1 + (p ⬝ᵥ p) * g1 ^ 2) * qDot A p ^ 2)

/-- **The density is the two-derivative response of the heat trace** to the potential rate
`F′ q̇` and the matrix perturbation `Ḣ`; for the other sign `Ḣ` enters as `−Ḣ`, with the same
trace of the square. -/
theorem secondOrderResponse_tendsto_traceDensity {s : ℝ} (hs : 0 < s) (g0 g1 : ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) :
    Filter.Tendsto (MatrixHeatTrace.secondOrderResponse s
        ((g0 ^ 2 + 2 * (p ⬝ᵥ p) * (g0 * g1)) * qDot A p) (diracHDot g0 g1 A p))
      (nhdsWithin 0 {0}ᶜ) (nhds ((traceDensity s g0 g1 A p : ℝ) : ℂ)) := by
  have h := MatrixHeatTrace.secondOrderResponse_tendsto hs
    ((g0 ^ 2 + 2 * (p ⬝ᵥ p) * (g0 * g1)) * qDot A p) (diracHDot g0 g1 A p)
  rw [trace_diracHDot_sq, Matrix.trace_one, Fintype.card_fin] at h
  convert h using 2
  unfold traceDensity
  push_cast
  ring

/-- The bracket of the Dirac kinetic density. -/
noncomputable def kineticBracket (s g0 g1 q : ℝ) : ℝ :=
  s ^ 2 / 2 * (q * g0 ^ 2 / 12 + 2 / 15 * q ^ 2 * (g0 * g1 + q * g1 ^ 2))
    - s ^ 3 / 90 * q ^ 2 * (g0 ^ 2 + 2 * q * (g0 * g1)) ^ 2

theorem sphereAvg_congr {f h : (Fin 3 → ℝ) → ℝ} (H : ∀ n, n ⬝ᵥ n = 1 → f n = h n) :
    sphereAvg f = sphereAvg h := by
  unfold sphereAvg
  congr 1
  refine intervalIntegral.integral_congr fun c hc => intervalIntegral.integral_congr fun φ _ => ?_
  rw [uIcc_of_le (by norm_num)] at hc
  have hr : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := sq_sqrt (by nlinarith [hc.1, hc.2])
  refine H _ ?_
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination hr + √(1 - c ^ 2) ^ 2 * sin_sq_add_cos_sq φ

private theorem double_integral_add_mul {F G : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) (a b u v u' v' : ℝ) :
    ∫ c in u..v, ∫ φ in u'..v', (a * F c φ + b * G c φ)
      = a * (∫ c in u..v, ∫ φ in u'..v', F c φ) + b * ∫ c in u..v, ∫ φ in u'..v', G c φ := by
  have hi : ∀ {F : ℝ → ℝ → ℝ}, Continuous (Function.uncurry F) → ∀ c : ℝ,
      IntervalIntegrable (F c) volume u' v' :=
    fun hF c => (hF.comp (Continuous.prodMk_right c)).intervalIntegrable _ _
  have ho : ∀ {F : ℝ → ℝ → ℝ}, Continuous (Function.uncurry F) →
      IntervalIntegrable (fun c => ∫ φ in u'..v', F c φ) volume u v :=
    fun hF => (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hF u' v').intervalIntegrable _ _
  have h1 : ∀ c : ℝ, (∫ φ in u'..v', (a * F c φ + b * G c φ))
      = a * (∫ φ in u'..v', F c φ) + b * ∫ φ in u'..v', G c φ := fun c => by
    rw [intervalIntegral.integral_add ((hi hF c).const_mul a) ((hi hG c).const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [h1]
  rw [intervalIntegral.integral_add ((ho hF).const_mul a) ((ho hG).const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem sphereAvg_add_mul {f h : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) (hh : Continuous h)
    (a b : ℝ) : sphereAvg (fun n => a * f n + b * h n) = a * sphereAvg f + b * sphereAvg h := by
  have hn : Continuous fun x : ℝ × ℝ =>
      (![√(1 - x.1 ^ 2) * cos x.2, √(1 - x.1 ^ 2) * sin x.2, x.1] : Fin 3 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hd := double_integral_add_mul
    (F := fun c φ => f ![√(1 - c ^ 2) * cos φ, √(1 - c ^ 2) * sin φ, c])
    (G := fun c φ => h ![√(1 - c ^ 2) * cos φ, √(1 - c ^ 2) * sin φ, c])
    (hf.comp hn) (hh.comp hn) a b (-1) 1 0 (2 * π)
  unfold sphereAvg
  rw [hd]
  ring

/-- **Angular average.** For a symmetric traceless metric rate `A` the density at momentum
`√q n`, averaged over directions `n`, is `2 tr A²` times the bracket. -/
theorem sphereAvg_traceDensity {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (htr : A.trace = 0) (s g0 g1 : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    sphereAvg (fun n => traceDensity s g0 g1 A (√q • n))
      = 2 * kineticBracket s g0 g1 q * (A * A).trace := by
  have hsq : √q * √q = q := mul_self_sqrt hq
  have key : ∀ n : Fin 3 → ℝ, n ⬝ᵥ n = 1 → traceDensity s g0 g1 A (√q • n)
      = (s ^ 2 / 2 * (g0 ^ 2 / 2 * q)) * (n ⬝ᵥ (A * A) *ᵥ n)
        + (-(s ^ 3 / 12) * (g0 ^ 2 + 2 * q * (g0 * g1)) ^ 2 * q ^ 2 * 2
            + s ^ 2 / 2 * (2 * (g0 * g1 + q * g1 ^ 2) * q ^ 2)) * (n ⬝ᵥ A *ᵥ n) ^ 2 := by
    intro n hn
    have e1 : (√q • n) ⬝ᵥ (√q • n) = q := by
      rw [smul_dotProduct, dotProduct_smul, hn, smul_eq_mul, smul_eq_mul, mul_one, hsq]
    have e2 : qDot A (√q • n) = -(q * (n ⬝ᵥ A *ᵥ n)) := by
      unfold qDot
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        hsq]
    have e3 : A *ᵥ (√q • n) ⬝ᵥ A *ᵥ (√q • n) = q * (n ⬝ᵥ (A * A) *ᵥ n) := by
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        hsq, ← mulVec_mulVec, dotProduct_mulVec n A, ← mulVec_transpose, hA.eq]
    unfold traceDensity
    rw [e1, e2, e3]
    ring
  rw [sphereAvg_congr key, sphereAvg_add_mul (by fun_prop) (by fun_prop), sphereAvg_quadForm,
    sphereAvg_quadForm_sq hA, htr]
  unfold kineticBracket
  ring

/-! ## The density of `ProperTimeExpansion` -/

open ProperTimeExpansion

/-- `g(q) = √(1 + ε q^(k−1))`, so that `q g² = q + ε q^k`. -/
noncomputable def disp (k : ℕ) (ε q : ℝ) : ℝ := √(1 + ε * q ^ (k - 1))

/-- `g′(q) = ε (k − 1) q^(k−2) / (2 g(q))`. -/
noncomputable def dispDeriv (k : ℕ) (ε q : ℝ) : ℝ :=
  ε * (((k - 1 : ℕ) : ℝ) * q ^ (k - 1 - 1)) / (2 * disp k ε q)

theorem disp_sq (k : ℕ) {ε q : ℝ} (hε : 0 ≤ ε) (hq : 0 ≤ q) :
    disp k ε q ^ 2 = 1 + ε * q ^ (k - 1) := sq_sqrt (by positivity)

theorem hasDerivAt_disp (k : ℕ) {ε q : ℝ} (hε : 0 ≤ ε) (hq : 0 ≤ q) :
    HasDerivAt (disp k ε) (dispDeriv k ε q) q := by
  have hp : (1 : ℝ) + ε * q ^ (k - 1) ≠ 0 := by positivity
  exact (((hasDerivAt_pow (k - 1) q).const_mul ε).const_add 1).sqrt hp

/-- The integrand of the kinetic density, written as the powers of `q` whose integrals are the
momentum integrals of `ProperTimeExpansion`. -/
private theorem integrand_expand {k : ℕ} (hk : 1 ≤ k) {ε q : ℝ} (hε : 0 ≤ ε) (hq : 0 < q)
    (s E : ℝ) :
    q ^ (1 / 2 : ℝ) * E * kineticBracket s (disp k ε q) (dispDeriv k ε q) q
      = s ^ 2 / 24 * (q ^ (5 / 2 - 1 : ℝ) * E)
        + s ^ 2 * ε * (1 / 24 + ((k : ℝ) - 1) / 30) * (q ^ ((k : ℝ) + 3 / 2 - 1) * E)
        + s ^ 2 * ε ^ 2 * ((k : ℝ) - 1) ^ 2 / 60
          * (q ^ (((2 * k : ℕ) : ℝ) + 1 / 2 - 1) * E / (1 + ε * q ^ (k - 1)))
        - s ^ 3 / 90 * (q ^ (7 / 2 - 1 : ℝ) * E)
        - s ^ 3 * k * ε / 45 * (q ^ ((k : ℝ) + 5 / 2 - 1) * E)
        - s ^ 3 * (k : ℝ) ^ 2 * ε ^ 2 / 90 * (q ^ (((2 * k : ℕ) : ℝ) + 3 / 2 - 1) * E) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hG := disp_sq (m + 1) hε hq.le
  have hg : 0 < disp (m + 1) ε q := sqrt_pos.mpr (by positivity)
  have hm : (m : ℝ) * q ^ (m - 1) * q = m * q ^ m := by
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  have hD : dispDeriv (m + 1) ε q * q = ε * (m * q ^ m) / (2 * disp (m + 1) ε q) := by
    unfold dispDeriv
    rw [← hm]
    simp only [Nat.add_sub_cancel]
    ring
  simp only [Nat.add_sub_cancel] at hG ⊢
  have hp : 0 < 1 + ε * q ^ m := by positivity
  have h01 : disp (m + 1) ε q * dispDeriv (m + 1) ε q * q = ε * (m * q ^ m) / 2 := by
    rw [mul_assoc, hD]; field_simp
  have h11 : (dispDeriv (m + 1) ε q * q) ^ 2
      = (ε * (m * q ^ m)) ^ 2 / (4 * (1 + ε * q ^ m)) := by
    rw [hD, div_pow, mul_pow 2, hG]; norm_num
  have r : ∀ (j : ℕ) (a : ℝ), a = 1 / 2 + j → q ^ a = q ^ (1 / 2 : ℝ) * q ^ j := by
    intro j a ha
    rw [ha, rpow_add hq, rpow_natCast]
  rw [r 1 (5 / 2 - 1) (by norm_num), r (m + 1) (((m + 1 : ℕ) : ℝ) + 3 / 2 - 1) (by push_cast; ring),
    r (2 * m + 1) (((2 * (m + 1) : ℕ) : ℝ) + 1 / 2 - 1) (by push_cast; ring),
    r 2 (7 / 2 - 1) (by norm_num), r (m + 2) (((m + 1 : ℕ) : ℝ) + 5 / 2 - 1) (by push_cast; ring),
    r (2 * m + 2) (((2 * (m + 1) : ℕ) : ℝ) + 3 / 2 - 1) (by push_cast; ring)]
  have hb : kineticBracket s (disp (m + 1) ε q) (dispDeriv (m + 1) ε q) q
      = s ^ 2 / 2 * (q * (1 + ε * q ^ m) / 12 + 2 / 15 * (q * (ε * (m * q ^ m) / 2)
          + q * ((ε * (m * q ^ m)) ^ 2 / (4 * (1 + ε * q ^ m)))))
        - s ^ 3 / 90 * q ^ 2 * (1 + ε * q ^ m + 2 * (ε * (m * q ^ m) / 2)) ^ 2 := by
    rw [← h01, ← h11, ← hG]
    unfold kineticBracket
    ring
  rw [hb]
  push_cast
  field_simp
  ring

private theorem integral_six {S : Set ℝ} {f1 f2 f3 f4 f5 f6 : ℝ → ℝ} (h1 : IntegrableOn f1 S)
    (h2 : IntegrableOn f2 S) (h3 : IntegrableOn f3 S) (h4 : IntegrableOn f4 S)
    (h5 : IntegrableOn f5 S) (h6 : IntegrableOn f6 S) (c1 c2 c3 c4 c5 c6 : ℝ) :
    ∫ q in S, (c1 * f1 q + c2 * f2 q + c3 * f3 q - c4 * f4 q - c5 * f5 q - c6 * f6 q)
      = c1 * (∫ q in S, f1 q) + c2 * (∫ q in S, f2 q) + c3 * (∫ q in S, f3 q)
        - c4 * (∫ q in S, f4 q) - c5 * (∫ q in S, f5 q) - c6 * ∫ q in S, f6 q := by
  have k2 := (h1.const_mul c1).add (h2.const_mul c2)
  have k3 := k2.add (h3.const_mul c3)
  have k4 := k3.sub (h4.const_mul c4)
  have k5 := k4.sub (h5.const_mul c5)
  have e6 := integral_sub k5 (h6.const_mul c6)
  have e5 := integral_sub k4 (h5.const_mul c5)
  have e4 := integral_sub k3 (h4.const_mul c4)
  have e3 := integral_add k2 (h3.const_mul c3)
  have e2 := integral_add (h1.const_mul c1) (h2.const_mul c2)
  simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul] at e2 e3 e4 e5 e6
  rw [e6, e5, e4, e3, e2]

/-- **The Dirac kinetic density is the momentum integral of the bracket.** -/
theorem diracKinDensity_eq_integral {k : ℕ} (hk : 1 ≤ k) {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) :
    diracKinDensity k ε t = 72 * (t⁻¹) ^ (1 / 2 : ℝ) / Gamma (5 / 2)
      * ∫ q in Ioi (0 : ℝ), q ^ (1 / 2 : ℝ) * exp (-(t⁻¹ * (q + ε * q ^ k)))
          * kineticBracket t⁻¹ (disp k ε q) (dispDeriv k ε q) q := by
  have hs : 0 < t⁻¹ := inv_pos.mpr ht
  have i1 := integrableOn_bent k (a := 5 / 2) (by norm_num) hε hs
  have i2 := integrableOn_bent k (a := (k : ℝ) + 3 / 2) (by positivity) hε hs
  have i4 := integrableOn_bent k (a := 7 / 2) (by norm_num) hε hs
  have i5 := integrableOn_bent k (a := (k : ℝ) + 5 / 2) (by positivity) hε hs
  have i6 := integrableOn_bent k (a := ((2 * k : ℕ) : ℝ) + 3 / 2) (by positivity) hε hs
  have i3 : IntegrableOn (fun q : ℝ => q ^ (((2 * k : ℕ) : ℝ) + 1 / 2 - 1)
      * exp (-(t⁻¹ * (q + ε * q ^ k))) / (1 + ε * q ^ (k - 1))) (Ioi 0) := by
    refine Integrable.mono' (integrableOn_bent k (a := ((2 * k : ℕ) : ℝ) + 1 / 2)
      (by positivity) hε hs) (by fun_prop : Measurable _).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun q hq => ?_)
    have hq0 : (0 : ℝ) < q := hq
    rw [norm_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))
  rw [setIntegral_congr_fun measurableSet_Ioi fun q hq => integrand_expand hk hε hq t⁻¹ _]
  rw [integral_six i1 i2 i3 i4 i5 i6]
  have N : ∀ a : ℝ, 0 < a → (∫ q in Ioi (0 : ℝ), q ^ (a - 1) * exp (-(t⁻¹ * (q + ε * q ^ k))))
      = normMoment k a ε t * (t ^ a * Gamma a) := fun a ha =>
    (div_mul_cancel₀ _ (mul_pos (rpow_pos_of_pos ht a) (Gamma_pos_of_pos ha)).ne').symm
  have ND : (∫ q in Ioi (0 : ℝ), q ^ (((2 * k : ℕ) : ℝ) + 1 / 2 - 1)
        * exp (-(t⁻¹ * (q + ε * q ^ k))) / (1 + ε * q ^ (k - 1)))
      = normDen k ε t * (t ^ (((2 * k : ℕ) : ℝ) + 1 / 2) * Gamma (((2 * k : ℕ) : ℝ) + 1 / 2)) :=
    (div_mul_cancel₀ _ (mul_pos (rpow_pos_of_pos ht _)
      (Gamma_pos_of_pos (by positivity))).ne').symm
  rw [N _ (by norm_num), N _ (by positivity), ND, N _ (by norm_num), N _ (by positivity),
    N _ (by positivity)]
  have g1 : Gamma (7 / 2 : ℝ) = 5 / 2 * Gamma (5 / 2) := by
    rw [← Gamma_add_one (by norm_num)]; norm_num
  have g2 : Gamma ((k : ℝ) + 5 / 2) = (k + 3 / 2) * Gamma ((k : ℝ) + 3 / 2) := by
    rw [← Gamma_add_one (by positivity)]; ring_nf
  have g0 : Gamma (5 / 2 : ℝ) ≠ 0 := (Gamma_pos_of_pos (by norm_num)).ne'
  have r : ∀ (j : ℕ) (a : ℝ), a = 1 / 2 + j → t ^ a = t ^ (1 / 2 : ℝ) * t ^ j := by
    intro j a ha
    rw [ha, rpow_add ht, rpow_natCast]
  have hr : t ^ (1 / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos ht _).ne'
  unfold diracKinDensity rho
  rw [g1, g2, inv_rpow ht.le]
  generalize normMoment k (5 / 2) ε t = n1
  generalize normMoment k ((k : ℝ) + 3 / 2) ε t = n2
  generalize normDen k ε t = n3
  generalize normMoment k (7 / 2) ε t = n4
  generalize normMoment k ((k : ℝ) + 5 / 2) ε t = n5
  generalize normMoment k (((2 * k : ℕ) : ℝ) + 3 / 2) ε t = n6
  generalize Gamma ((k : ℝ) + 3 / 2) = G2
  generalize Gamma (((2 * k : ℕ) : ℝ) + 1 / 2) = G3
  generalize Gamma (((2 * k : ℕ) : ℝ) + 3 / 2) = G6
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [r 2 (5 / 2) (by norm_num), r (m + 2) (((m + 1 : ℕ) : ℝ) + 3 / 2) (by push_cast; ring),
    r (2 * m + 2) (((2 * (m + 1) : ℕ) : ℝ) + 1 / 2) (by push_cast; ring),
    r 3 (7 / 2) (by norm_num), r (m + 3) (((m + 1 : ℕ) : ℝ) + 5 / 2) (by push_cast; ring),
    r (2 * m + 3) (((2 * (m + 1) : ℕ) : ℝ) + 3 / 2) (by push_cast; ring),
    show m + 1 - 1 = m by omega, show 2 * (m + 1) - 1 - 1 = 2 * m by omega]
  generalize t ^ (1 / 2 : ℝ) = R at hr ⊢
  field_simp
  ring

/-- **The Dirac kinetic density is the averaged trace of the squared operator.**  For a symmetric
traceless metric rate `A`, the density times `tr A²` is the momentum integral, in `q = |p|²`, of
the heat weight times the sphere average of the two-derivative trace response. -/
theorem diracKinDensity_mul_trace {k : ℕ} (hk : 1 ≤ k) {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (htr : A.trace = 0) :
    diracKinDensity k ε t * (A * A).trace = 36 * (t⁻¹) ^ (1 / 2 : ℝ) / Gamma (5 / 2)
      * ∫ q in Ioi (0 : ℝ), q ^ (1 / 2 : ℝ) * exp (-(t⁻¹ * (q + ε * q ^ k)))
          * sphereAvg (fun n => traceDensity t⁻¹ (disp k ε q) (dispDeriv k ε q) A (√q • n)) := by
  have h : ∀ q ∈ Ioi (0 : ℝ), q ^ (1 / 2 : ℝ) * exp (-(t⁻¹ * (q + ε * q ^ k)))
        * sphereAvg (fun n => traceDensity t⁻¹ (disp k ε q) (dispDeriv k ε q) A (√q • n))
      = 2 * (A * A).trace * (q ^ (1 / 2 : ℝ) * exp (-(t⁻¹ * (q + ε * q ^ k)))
        * kineticBracket t⁻¹ (disp k ε q) (dispDeriv k ε q) q) := fun q hq => by
    rw [sphereAvg_traceDensity hA htr _ _ _ (le_of_lt hq)]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_const_mul,
    diracKinDensity_eq_integral hk hε ht]
  ring

end SKEFTHawking.DiracKineticTrace
