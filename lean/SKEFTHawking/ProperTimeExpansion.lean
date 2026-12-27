import SKEFTHawking.RegulatorShape
import Mathlib

/-!
# First-order tensor speed from the proper-time integrals

## Overview

`InducedTensorSpeed` and `RegulatorShape` state the first-order coefficient of
the induced tensor speed, its shift under a curvature coupling and its
dependence on the regulator as definitions. This module derives them from the
proper-time integrals of the heat-kernel densities; the densities, with their
coupling terms, are inputs (see Scope).

The starting point is the heat-kernel trace of a loop with dispersion
`F(q) = q + ε q^k`, written as momentum integrals at fixed proper time `s`
(Nesterov and Solodukhin, arXiv:1007.1246, Eqs. (6.24)–(6.27) for the
scalar). The module works in the inverse proper time `t = 1/s`, in which the
proper-time measure `ds/s²` of the two coefficients is `dt`, and in units of
the cutoff, so that `ε = (Λ/M)^(2k−2)`, a regulator is a weight `w(t)` and
the sharp cutoff is `RegulatorShape.sharp`.

What is proved:

- the momentum integral `bentMoment` lies between its first-order expansion
  in `ε` and that expansion plus an explicit second-order term
  (`bentMoment_bounds`), from `1 − y ≤ e^(−y) ≤ 1 − y + y²/2`;
- the gradient and kinetic coefficients of the scalar loop with operator
  `Δ_τ + F(Δ) + ε (v R + u K_ij K^ij) Δ^(k−1)`, as integrals over `t` against
  the weight, equal `m₁ − a_k (1 + 12 v) m_k ε` and
  `m₁ − (B_k − E_k − 12 u a_k) m_k ε` up to explicit multiples of
  `m_(2k−1) ε²` (`gradCoeff_expansion`, `kinCoeff_expansion`), where `m_j` is
  `RegulatorShape.invMoment j w`;
- their ratio has right derivative
  `scalarCompletionCoeff k (v + u) · k m_k / m₁` at `ε = 0`
  (`inducedSpeedSq_hasDerivWithinAt`): at first order in `ε` the
  spatial-curvature coupling `v` and the extrinsic-curvature coupling `u` shift
  the speed through their sum. At finite `ε` the ratio depends on `v` and `u`
  separately, while the difference of the two coefficients depends on `v + u`
  alone (`gradCoeff_sub_kinCoeff`).
  `InducedTensorSpeed.scalarCompletionCoeff k v` is the case `u = 0`. For the
  sharp cutoff the derivative is `scalarCompletionCoeff k (v + u)`, and
  `tensorSpeedCoeff k` at `v = u = 0`. In the variable `m₁^(k−1) ε` it is
  `shapedCoeff (scalarCompletionCoeff k (v + u)) k w`
  (`inducedSpeedSq_rescaled_hasDerivWithinAt`);
- the same statements for the Dirac loop whose higher-derivative function
  acts on `D̸₃² − η R/4`, with `diracCompletionCoeff k η`
  (`diracInducedSpeedSq_hasDerivWithinAt` and the two after it). No
  extrinsic-curvature coupling is included for the Dirac loop;
- at `v = u = 0` the scalar densities are the expressions of the source
  (`gradDensity_eq_source`; `kinDensityMinimal_eq_source` with
  `kinDensity_zero`).

## Scope

The heat-kernel trace formulas are inputs. They enter as the definitions
`gradDensity`, `kinDensityMinimal`, `kinDensity` and `diracKinDensity`:

- the scalar gradient and kinetic densities at `v = u = 0` are Eq. (6.25) of
  the source at `d = 4`;
- the coupling terms of `gradDensity` and `kinDensity` are the first-order
  perturbation of the trace in the coupling,
  `−s ε (v R + u K_ij K^ij) Tr(Δ^(k−1) e^(−sF(Δ)))`, added to the
  coefficients of `R` and of `K_ij K^ij`. Higher orders in the coupling, and
  its ordering with `Δ^(k−1)`, contribute only beyond second derivative order;
- the gradient density of the Dirac loop is taken to be the scalar one with
  `v = η (k − 1) / 2`. The term of `H²` linear in the curvature is
  `−(η R / 4)(F′ − F/q)`, with `F′ − F/q = (k − 1) ε q^(k−1)`, and the curvature
  coefficient of the spinor trace, from `D̸₃² = Δ + R/4`, is `−1/2` per
  component of the scalar one for every `ε`; dividing by `−1/2` gives `v`;
- the Dirac kinetic density is the trace formula for homogeneous
  transverse-traceless perturbations, with the angular averages
  `⟨(ḣ_ij p_i p_j)²⟩ = (2/15) q² ḣ²` and `⟨ḣ_ai p_i ḣ_aj p_j⟩ = (1/3) q ḣ²`
  taken and the polynomial in `ε` multiplied out. It is this project's own
  calculation and is not taken from a published source. Its reduction from
  the trace is not formalized, and no source-form identity is proved for it;
- the squared speed is defined as the ratio `−b₁ / b₂` of the gradient and
  kinetic coefficients. That this ratio is the speed of transverse-traceless
  modes is the quadratic action of those modes and is not derived here.

No statement here derives these traces from an action. The couplings `v` and
`u` do not exhaust the operators the foliation symmetry allows.

The rescaled variable `m₁^(k−1) ε` is `(Λ_eff/M)^(2k−2)` for
`Λ_eff² = m₁ Λ²`, the cutoff scale that gives the leading coefficient its
sharp-cutoff value; that this scale is the one fixed by the induced Newton
constant is the Lorentz-invariant relation and is not a theorem here.

The weight must be non-negative on `t > 0` with positive first moment and
finite moment of order `2k − 1`; the `k`-th is then finite
(`integrableOn_mid_moment`). The second-order bounds use the
moment of order `2k − 1`; for a weight whose `k`-th moment is finite and
whose `(2k − 1)`-th is not, the theorems here do not apply. All statements
take `ε ≥ 0`, so the derivative is one-sided: for `ε < 0` and `k ≥ 2` the
momentum integrals diverge.
-/

namespace SKEFTHawking.ProperTimeExpansion

open MeasureTheory Set Real
open SKEFTHawking.InducedTensorSpeed SKEFTHawking.RegulatorShape

/-! ## 1. The momentum integral with a bent dispersion -/

/-- `∫₀^∞ q^(a−1) e^(−s (q + ε q^k)) dq`: the momentum integral of the heat
    kernel of `F(Δ)`, `F(q) = q + ε q^k`. -/
noncomputable def bentMoment (k : ℕ) (a ε s : ℝ) : ℝ :=
  ∫ q in Ioi (0 : ℝ), q ^ (a - 1) * exp (-(s * (q + ε * q ^ k)))

private theorem exp_neg_le_quadratic {y : ℝ} (hy : 0 ≤ y) :
    exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have hmono : MonotoneOn (fun y : ℝ => 1 - y + y ^ 2 / 2 - exp (-y)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro x hx
    have hd : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2 - exp (-y))
        (0 - 1 + (2 * x ^ 1 * 1) / 2 - exp (-x) * (-1)) x :=
      (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).add
        (((hasDerivAt_id x).pow 2).div_const 2)).sub ((hasDerivAt_id x).neg.exp)
    rw [hd.deriv]
    have := one_sub_le_exp_neg x
    simp only [pow_one]
    linarith
  have h := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
  simp at h
  linarith

private theorem integrableOn_moment {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    IntegrableOn (fun q : ℝ => q ^ (a - 1) * exp (-(s * q))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1) (b := s)
    (by linarith) one_pos hs
  refine h.congr_fun (fun q _ => ?_) measurableSet_Ioi
  simp [rpow_one]

private theorem rpow_mul_pow {q : ℝ} (hq : 0 < q) (a : ℝ) (j : ℕ) :
    q ^ (a - 1) * q ^ j = q ^ (a + j - 1) := by
  rw [← rpow_natCast q j, ← rpow_add hq]
  congr 1
  ring

private theorem integrableOn_bent (k : ℕ) {a ε s : ℝ} (ha : 0 < a) (hε : 0 ≤ ε)
    (hs : 0 < s) :
    IntegrableOn (fun q : ℝ => q ^ (a - 1) * exp (-(s * (q + ε * q ^ k)))) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_moment ha hs) ?_ ?_
  · exact (by fun_prop : Measurable fun q : ℝ =>
      q ^ (a - 1) * exp (-(s * (q + ε * q ^ k)))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun q hq => ?_)
    have hq0 : (0 : ℝ) < q := hq
    have hp : 0 ≤ q ^ (a - 1) := rpow_nonneg hq0.le _
    rw [norm_mul, norm_of_nonneg hp, norm_of_nonneg (exp_pos _).le]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hp
    have : 0 ≤ s * (ε * q ^ k) := by positivity
    linarith

/-- The momentum integral lies between its first-order expansion in `ε` and
    that expansion plus an explicit second-order term. -/
theorem bentMoment_bounds (k : ℕ) {a ε s : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) (hs : 0 < s) :
    moment a s - s * ε * moment (a + k) s ≤ bentMoment k a ε s ∧
      bentMoment k a ε s ≤ moment a s - s * ε * moment (a + k) s
        + (s * ε) ^ 2 / 2 * moment (a + (2 * k : ℕ)) s := by
  have hak : 0 < a + k := by positivity
  have ha2k : 0 < a + (2 * k : ℕ) := by positivity
  have i0 := integrableOn_moment ha hs
  have i1 := integrableOn_moment hak hs
  have i2 := integrableOn_moment ha2k hs
  have ib := integrableOn_bent k ha hε hs
  have hsplit : ∀ q : ℝ, 0 < q →
      q ^ (a - 1) * exp (-(s * (q + ε * q ^ k)))
        = q ^ (a - 1) * exp (-(s * q)) * exp (-(s * ε * q ^ k)) := by
    intro q _
    rw [mul_assoc, ← exp_add]
    congr 2
    ring
  have hlow : ∀ q ∈ Ioi (0 : ℝ),
      q ^ (a - 1) * exp (-(s * q)) - s * ε * (q ^ (a + k - 1) * exp (-(s * q)))
        ≤ q ^ (a - 1) * exp (-(s * (q + ε * q ^ k))) := by
    intro q hq
    have hq0 : (0 : ℝ) < q := hq
    rw [hsplit q hq0, ← rpow_mul_pow hq0 a k]
    have hb := one_sub_le_exp_neg (s * ε * q ^ k)
    have hp : 0 ≤ q ^ (a - 1) * exp (-(s * q)) :=
      mul_nonneg (rpow_nonneg hq0.le _) (exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left hb hp]
  have hupp : ∀ q ∈ Ioi (0 : ℝ),
      q ^ (a - 1) * exp (-(s * (q + ε * q ^ k)))
        ≤ q ^ (a - 1) * exp (-(s * q)) - s * ε * (q ^ (a + k - 1) * exp (-(s * q)))
          + (s * ε) ^ 2 / 2 * (q ^ (a + (2 * k : ℕ) - 1) * exp (-(s * q))) := by
    intro q hq
    have hq0 : (0 : ℝ) < q := hq
    rw [hsplit q hq0, ← rpow_mul_pow hq0 a k, ← rpow_mul_pow hq0 a (2 * k)]
    have hy : 0 ≤ s * ε * q ^ k := by positivity
    have hb := exp_neg_le_quadratic hy
    have hp : 0 ≤ q ^ (a - 1) * exp (-(s * q)) :=
      mul_nonneg (rpow_nonneg hq0.le _) (exp_pos _).le
    have hpow : q ^ (2 * k) = (q ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [hpow]
    nlinarith [mul_le_mul_of_nonneg_left hb hp]
  have e1 : ∫ q in Ioi (0 : ℝ),
      (q ^ (a - 1) * exp (-(s * q)) - s * ε * (q ^ (a + k - 1) * exp (-(s * q))))
        = moment a s - s * ε * moment (a + k) s := by
    rw [integral_sub i0 (i1.const_mul _), integral_const_mul]
    rfl
  have e2 : ∫ q in Ioi (0 : ℝ),
      (q ^ (a - 1) * exp (-(s * q)) - s * ε * (q ^ (a + k - 1) * exp (-(s * q)))
        + (s * ε) ^ 2 / 2 * (q ^ (a + (2 * k : ℕ) - 1) * exp (-(s * q))))
        = moment a s - s * ε * moment (a + k) s
          + (s * ε) ^ 2 / 2 * moment (a + (2 * k : ℕ)) s := by
    have h := integral_add (i0.sub (i1.const_mul (s * ε))) (i2.const_mul ((s * ε) ^ 2 / 2))
    simp only [Pi.sub_apply] at h
    rw [h, e1, integral_const_mul]
    rfl
  constructor
  · rw [← e1]
    exact setIntegral_mono_on (i0.sub (i1.const_mul _)) ib measurableSet_Ioi hlow
  · rw [← e2]
    exact setIntegral_mono_on ib ((i0.sub (i1.const_mul _)).add (i2.const_mul _))
      measurableSet_Ioi hupp

theorem bentMoment_nonneg (k : ℕ) (a ε s : ℝ) : 0 ≤ bentMoment k a ε s :=
  setIntegral_nonneg measurableSet_Ioi fun _ hq =>
    mul_nonneg (rpow_nonneg (le_of_lt hq) _) (exp_pos _).le

theorem bentMoment_le_moment (k : ℕ) {a ε s : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) (hs : 0 < s) :
    bentMoment k a ε s ≤ moment a s := by
  refine setIntegral_mono_on (integrableOn_bent k ha hε hs) (integrableOn_moment ha hs)
    measurableSet_Ioi fun q hq => ?_
  have hq0 : (0 : ℝ) < q := hq
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (rpow_nonneg hq0.le _)
  have : 0 ≤ s * (ε * q ^ k) := by positivity
  linarith

/-! ## 2. Normalised momentum integrals in the inverse proper time -/

/-- `Γ(a + j) / Γ(a)`. -/
noncomputable def gammaRatio (a : ℝ) (j : ℕ) : ℝ := Gamma (a + j) / Gamma a

theorem gammaRatio_nonneg {a : ℝ} (ha : 0 < a) (j : ℕ) : 0 ≤ gammaRatio a j :=
  div_nonneg (Gamma_pos_of_pos (by positivity)).le (Gamma_pos_of_pos ha).le

/-- The momentum integral at proper time `s = 1/t`, divided by its value
    `t^a Γ(a)` at `ε = 0`. -/
noncomputable def normMoment (k : ℕ) (a ε t : ℝ) : ℝ :=
  bentMoment k a ε t⁻¹ / (t ^ a * Gamma a)

private theorem moment_inv {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    moment a t⁻¹ = t ^ a * Gamma a := by
  rw [moment_eq ha (inv_pos.mpr ht), one_div, inv_inv]

theorem normMoment_nonneg (k : ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (ε : ℝ) :
    0 ≤ normMoment k a ε t :=
  div_nonneg (bentMoment_nonneg k a ε _)
    (mul_nonneg (rpow_nonneg ht.le _) (Gamma_pos_of_pos ha).le)

theorem normMoment_le_one (k : ℕ) {a ε t : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) (ht : 0 < t) :
    normMoment k a ε t ≤ 1 := by
  have hD : 0 < t ^ a * Gamma a := mul_pos (rpow_pos_of_pos ht _) (Gamma_pos_of_pos ha)
  unfold normMoment
  rw [div_le_one hD, ← moment_inv ha ht]
  exact bentMoment_le_moment k ha hε (inv_pos.mpr ht)

/-- First-order expansion of the normalised momentum integral, with an
    explicit second-order bound. -/
theorem normMoment_bounds {k : ℕ} (hk : 1 ≤ k) {a ε t : ℝ} (ha : 0 < a) (hε : 0 ≤ ε)
    (ht : 0 < t) :
    1 - gammaRatio a k * ε * t ^ (k - 1) ≤ normMoment k a ε t ∧
      normMoment k a ε t ≤ 1 - gammaRatio a k * ε * t ^ (k - 1)
        + gammaRatio a (2 * k) / 2 * ε ^ 2 * t ^ (2 * k - 1 - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hG : 0 < Gamma a := Gamma_pos_of_pos ha
  have hta : 0 < t ^ a := rpow_pos_of_pos ht _
  have hD : 0 < t ^ a * Gamma a := mul_pos hta hG
  have hb := bentMoment_bounds (n + 1) ha hε (inv_pos.mpr ht)
  have hak : 0 < a + ((n + 1 : ℕ) : ℝ) := by positivity
  have ha2k : 0 < a + ((2 * (n + 1) : ℕ) : ℝ) := by positivity
  rw [moment_inv ha ht, moment_inv hak ht, moment_inv ha2k ht,
    rpow_add ht, rpow_add ht, rpow_natCast, rpow_natCast] at hb
  have e1 : (n + 1 - 1 : ℕ) = n := by omega
  have e2 : (2 * (n + 1) - 1 - 1 : ℕ) = 2 * n := by omega
  rw [e1, e2]
  unfold normMoment gammaRatio
  constructor
  · rw [le_div_iff₀ hD]
    calc (1 - Gamma (a + ((n + 1 : ℕ) : ℝ)) / Gamma a * ε * t ^ n) * (t ^ a * Gamma a)
        = t ^ a * Gamma a
          - t⁻¹ * ε * (t ^ a * t ^ (n + 1) * Gamma (a + ((n + 1 : ℕ) : ℝ))) := by
          field_simp
          ring
      _ ≤ _ := hb.1
  · rw [div_le_iff₀ hD]
    calc bentMoment (n + 1) a ε t⁻¹ ≤ _ := hb.2
      _ = (1 - Gamma (a + ((n + 1 : ℕ) : ℝ)) / Gamma a * ε * t ^ n
            + Gamma (a + ((2 * (n + 1) : ℕ) : ℝ)) / Gamma a / 2 * ε ^ 2 * t ^ (2 * n))
              * (t ^ a * Gamma a) := by
          field_simp
          ring

theorem measurable_normMoment (k : ℕ) (a ε : ℝ) : Measurable (normMoment k a ε) := by
  have hf : StronglyMeasurable (fun p : ℝ × ℝ =>
      p.2 ^ (a - 1) * exp (-(p.1⁻¹ * (p.2 + ε * p.2 ^ k)))) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ =>
      p.2 ^ (a - 1) * exp (-(p.1⁻¹ * (p.2 + ε * p.2 ^ k)))).stronglyMeasurable
  have hm : Measurable fun t : ℝ => bentMoment k a ε t⁻¹ :=
    (hf.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
  unfold normMoment
  fun_prop

/-! ## 3. The proper-time integral against a regulator weight -/

/-- The moment of order `k` is finite when those of orders `1` and `2k − 1` are:
    `t^(k−1) ≤ 1 + t^(2k−2)`. -/
theorem integrableOn_mid_moment {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ}
    (h1 : IntegrableOn w (Ioi 0))
    (h2 : IntegrableOn (fun t => t ^ (2 * k - 1 - 1) * w t) (Ioi 0)) :
    IntegrableOn (fun t => t ^ (k - 1) * w t) (Ioi 0) := by
  refine Integrable.mono' (h1.norm.add h2.norm)
    ((continuous_pow (k - 1)).aestronglyMeasurable.mul h1.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
  have hp : 0 ≤ t ^ (k - 1) := pow_nonneg (le_of_lt ht) _
  have he : t ^ (2 * k - 1 - 1) = (t ^ (k - 1)) ^ 2 := by
    rw [← pow_mul]; congr 1; omega
  simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, he, abs_of_nonneg hp,
    abs_of_nonneg (sq_nonneg (t ^ (k - 1)))]
  nlinarith [abs_nonneg (w t), mul_nonneg (abs_nonneg (w t)) (sq_nonneg (t ^ (k - 1) - 1)),
    mul_nonneg (abs_nonneg (w t)) hp]

/-- A density that is `1 − c t^(k−1)` up to `e t^(2k−2)` integrates against
    a non-negative weight to `m₁ − c m_k` up to `e m_(2k−1)`. -/
theorem integral_weight_mul_sub_le {k : ℕ} (hk1 : 1 ≤ k) {w D : ℝ → ℝ} {c e : ℝ}
    (hw0 : ∀ t, 0 < t → 0 ≤ w t) (hD : Measurable D)
    (h1 : IntegrableOn w (Ioi 0))
    (h2 : IntegrableOn (fun t => t ^ (2 * k - 1 - 1) * w t) (Ioi 0))
    (hb : ∀ t, 0 < t → |D t - (1 - c * t ^ (k - 1))| ≤ e * t ^ (2 * k - 1 - 1)) :
    |(∫ t in Ioi (0 : ℝ), w t * D t) - (invMoment 1 w - c * invMoment k w)|
      ≤ e * invMoment (2 * k - 1) w := by
  have hk := integrableOn_mid_moment hk1 h1 h2
  have h1' : IntegrableOn (fun t : ℝ => t ^ (1 - 1) * w t) (Ioi 0) := by
    simpa using h1
  have hmain : IntegrableOn (fun t => t ^ (1 - 1) * w t - c * (t ^ (k - 1) * w t)) (Ioi 0) :=
    h1'.sub (hk.const_mul c)
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      ‖w t * D t - (t ^ (1 - 1) * w t - c * (t ^ (k - 1) * w t))‖
        ≤ e * (t ^ (2 * k - 1 - 1) * w t) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hw := hw0 t ht0
    have : w t * D t - (t ^ (1 - 1) * w t - c * (t ^ (k - 1) * w t))
        = w t * (D t - (1 - c * t ^ (k - 1))) := by simp; ring
    rw [this, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    calc w t * |D t - (1 - c * t ^ (k - 1))|
        ≤ w t * (e * t ^ (2 * k - 1 - 1)) := mul_le_mul_of_nonneg_left (hb t ht0) hw
      _ = e * (t ^ (2 * k - 1 - 1) * w t) := by ring
  have hae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖w t * D t - (t ^ (1 - 1) * w t - c * (t ^ (k - 1) * w t))‖
        ≤ e * (t ^ (2 * k - 1 - 1) * w t) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hpt)
  have hdiff : IntegrableOn
      (fun t => w t * D t - (t ^ (1 - 1) * w t - c * (t ^ (k - 1) * w t))) (Ioi 0) :=
    Integrable.mono' (h2.const_mul e)
      ((h1.aestronglyMeasurable.mul hD.aestronglyMeasurable).sub
        hmain.aestronglyMeasurable) hae
  have hwD : IntegrableOn (fun t => w t * D t) (Ioi 0) := by
    have := hdiff.add hmain
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp
  have hsplit : (∫ t in Ioi (0 : ℝ), w t * D t) - (invMoment 1 w - c * invMoment k w)
      = ∫ t in Ioi (0 : ℝ),
          (w t * D t - (t ^ (1 - 1) * w t - c * (t ^ (k - 1) * w t))) := by
    rw [integral_sub hwD hmain, integral_sub h1' (hk.const_mul c), integral_const_mul]
    rfl
  rw [hsplit, ← Real.norm_eq_abs]
  have hle := norm_integral_le_of_norm_le (h2.const_mul e) hae
  rw [integral_const_mul] at hle
  exact hle

/-- A function within `C x²` of `c + d x` on `x ≥ 0` has value `c` and
    right derivative `d` at `0`. -/
theorem hasDerivWithinAt_of_quadratic_bound {f : ℝ → ℝ} {c d C : ℝ}
    (h : ∀ x, 0 ≤ x → |f x - (c + d * x)| ≤ C * x ^ 2) :
    f 0 = c ∧ HasDerivWithinAt f d (Ici 0) 0 := by
  have h0 : f 0 = c := by
    have := h 0 le_rfl
    simp at this
    linarith
  refine ⟨h0, ?_⟩
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro r hr
  have hball : Metric.ball (0 : ℝ) (r / (|C| + 1)) ∈ nhds (0 : ℝ) :=
    Metric.ball_mem_nhds 0 (by positivity)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hball] with x hx hxb
  have hx0 : (0 : ℝ) ≤ x := hx
  have hxlt : x < r / (|C| + 1) := by
    have := Metric.mem_ball.mp hxb
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hx0] at this
  have hCx : (|C| + 1) * x < r := by
    rwa [lt_div_iff₀ (by positivity), mul_comm] at hxlt
  have hb := h x hx0
  rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx0, smul_eq_mul]
  have : f x - c - x * d = f x - (c + d * x) := by ring
  rw [this]
  calc |f x - (c + d * x)| ≤ C * x ^ 2 := hb
    _ ≤ |C| * x ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg x)
    _ ≤ r * x := by nlinarith [abs_nonneg C]

/-! ## 4. The heat-kernel densities of the scalar loop -/

/-- Density of the gradient coefficient, `6 (4π)² s B₁(s)` at `s = 1/t`, for
    the operator `Δ_τ + F(Δ) + v ε R Δ^(k−1)`. The first term is
    `s^(1/2) P₁(s)`; the second is the first-order term in the curvature
    coupling, `−6 v ε s^(3/2) Γ(3/2)⁻¹ ∫ q^(k−1/2) e^(−s F(q)) dq`. -/
noncomputable def gradDensity (k : ℕ) (v ε t : ℝ) : ℝ :=
  normMoment k (1 / 2) ε t
    - 6 * v * ε * t ^ (k - 1) * (Gamma (k + 1 / 2) / Gamma (3 / 2))
        * normMoment k (k + 1 / 2) ε t

/-- Density of the kinetic coefficient, `−6 (4π)² s B₂(s)` at `s = 1/t`:
    `s^(3/2) P₃(s) + s^(5/2) P̃₇(s)`, with `F″(q) = ε k (k − 1) q^(k−2)`. -/
noncomputable def kinDensityMinimal (k : ℕ) (ε t : ℝ) : ℝ :=
  normMoment k (3 / 2) ε t + ε * momentE k * t ^ (k - 1) * normMoment k (k + 3 / 2) ε t

/-- Gradient coefficient for the regulator weight `w`: `−b₁` in units of
    `1 / (12 (4π)²)`. -/
noncomputable def gradCoeff (w : ℝ → ℝ) (k : ℕ) (v ε : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), w t * gradDensity k v ε t

/-- Second-order constant of the gradient coefficient. -/
noncomputable def gradErr (k : ℕ) (v : ℝ) : ℝ :=
  gammaRatio (1 / 2) (2 * k) / 2 + 12 * |v| * momentA k * gammaRatio (k + 1 / 2) k

/-- Second-order constant of the kinetic coefficient. -/
noncomputable def kinErrMinimal (k : ℕ) : ℝ :=
  gammaRatio (3 / 2) (2 * k) / 2 + momentE k * gammaRatio (k + 3 / 2) k

private theorem gammaRatio_half (k : ℕ) : gammaRatio (1 / 2) k = momentA k := by
  unfold gammaRatio momentA
  rw [add_comm]

private theorem gammaRatio_three_halves (k : ℕ) : gammaRatio (3 / 2) k = momentB k := by
  unfold gammaRatio momentB
  rw [add_comm]

private theorem gamma_ratio_three_halves (k : ℕ) :
    Gamma (k + 1 / 2) / Gamma (3 / 2) = 2 * momentA k := by
  have h := Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h
  have hG : 0 < Gamma (1 / 2) := Gamma_pos_of_pos (by norm_num)
  unfold momentA
  rw [h]
  field_simp

theorem momentE_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ momentE k := by
  unfold momentE
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hG1 : 0 < Gamma ((k : ℝ) + 3 / 2) := Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Gamma (7 / 2 : ℝ) := Gamma_pos_of_pos (by norm_num)
  have : 0 ≤ (k : ℝ) * (k - 1) := mul_nonneg (by positivity) (by linarith)
  positivity

private theorem pow_two_k {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    t ^ (2 * k - 1 - 1) = (t ^ (k - 1)) ^ 2 := by
  rw [← pow_mul]
  congr 1
  omega

theorem gradDensity_bound {k : ℕ} (hk : 1 ≤ k) (v : ℝ) {ε t : ℝ} (hε : 0 ≤ ε)
    (ht : 0 < t) :
    |gradDensity k v ε t - (1 - momentA k * (1 + 12 * v) * ε * t ^ (k - 1))|
      ≤ gradErr k v * ε ^ 2 * t ^ (2 * k - 1 - 1) := by
  have hb := normMoment_bounds hk (a := 1 / 2) (by norm_num) hε ht
  have hk2 : (0 : ℝ) < k + 1 / 2 := by positivity
  have hb2 := normMoment_bounds hk hk2 hε ht
  have hle := normMoment_le_one k hk2 hε ht
  have hr := gammaRatio_nonneg hk2 k
  have ha := (momentA_pos k).le
  rw [gammaRatio_half] at hb
  rw [pow_two_k hk] at hb ⊢
  unfold gradDensity gradErr
  rw [gamma_ratio_three_halves]
  set p := t ^ (k - 1) with hp
  have hp0 : 0 ≤ p := pow_nonneg ht.le _
  set N1 := normMoment k (1 / 2) ε t
  set N2 := normMoment k (k + 1 / 2) ε t
  set r := gammaRatio (k + 1 / 2) k
  set c1 := gammaRatio (1 / 2) (2 * k)
  set a := momentA k
  have hx : 0 ≤ a * ε * p := by positivity
  have h1 : 0 ≤ 1 - N2 := by linarith
  have h2 : 1 - N2 ≤ r * ε * p := by linarith [hb2.1]
  have key : N1 - 6 * v * ε * p * (2 * a) * N2 - (1 - a * (1 + 12 * v) * ε * p)
      = (N1 - (1 - a * ε * p)) + 12 * v * (a * ε * p) * (1 - N2) := by ring
  rw [key]
  have habs : |12 * v * (a * ε * p) * (1 - N2)| ≤ 12 * |v| * (a * ε * p) * (r * ε * p) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg h1,
      abs_of_nonneg (show (0 : ℝ) ≤ 12 by norm_num)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hfirst : |N1 - (1 - a * ε * p)| ≤ c1 / 2 * ε ^ 2 * p ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [hb.1, hb.2, sq_nonneg (ε * p), gammaRatio_nonneg
      (a := 1 / 2) (by norm_num) (2 * k)]
  calc |N1 - (1 - a * ε * p) + 12 * v * (a * ε * p) * (1 - N2)|
      ≤ |N1 - (1 - a * ε * p)| + |12 * v * (a * ε * p) * (1 - N2)| := abs_add_le _ _
    _ ≤ c1 / 2 * ε ^ 2 * p ^ 2 + 12 * |v| * (a * ε * p) * (r * ε * p) := add_le_add hfirst habs
    _ = (c1 / 2 + 12 * |v| * a * r) * ε ^ 2 * p ^ 2 := by ring

theorem kinDensityMinimal_bound {k : ℕ} (hk : 1 ≤ k) {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) :
    |kinDensityMinimal k ε t - (1 - (momentB k - momentE k) * ε * t ^ (k - 1))|
      ≤ kinErrMinimal k * ε ^ 2 * t ^ (2 * k - 1 - 1) := by
  have hb := normMoment_bounds hk (a := 3 / 2) (by norm_num) hε ht
  have hk2 : (0 : ℝ) < k + 3 / 2 := by positivity
  have hb2 := normMoment_bounds hk hk2 hε ht
  have hle := normMoment_le_one k hk2 hε ht
  have hr := gammaRatio_nonneg hk2 k
  have hE := momentE_nonneg hk
  have hc1 := gammaRatio_nonneg (a := 3 / 2) (by norm_num) (2 * k)
  rw [gammaRatio_three_halves] at hb
  rw [pow_two_k hk] at hb ⊢
  unfold kinDensityMinimal kinErrMinimal
  set p := t ^ (k - 1) with hp
  have hp0 : 0 ≤ p := pow_nonneg ht.le _
  set N1 := normMoment k (3 / 2) ε t
  set N2 := normMoment k (k + 3 / 2) ε t
  set r := gammaRatio (k + 3 / 2) k
  set c1 := gammaRatio (3 / 2) (2 * k)
  set B := momentB k
  set E := momentE k
  have hx : 0 ≤ E * ε * p := by positivity
  have h1 : 0 ≤ 1 - N2 := by linarith
  have h2 : 1 - N2 ≤ r * ε * p := by linarith [hb2.1]
  have h3 : E * ε * p * (1 - N2) ≤ E * ε * p * (r * ε * p) :=
    mul_le_mul_of_nonneg_left h2 hx
  have h4 : 0 ≤ E * ε * p * (1 - N2) := mul_nonneg hx h1
  have h5 : 0 ≤ E * r * ε ^ 2 * p ^ 2 := by positivity
  have h6 : 0 ≤ c1 / 2 * ε ^ 2 * p ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith [hb.1, hb.2]

theorem measurable_gradDensity (k : ℕ) (v ε : ℝ) : Measurable (gradDensity k v ε) :=
  (measurable_normMoment k (1 / 2) ε).sub
    ((((measurable_const.mul (measurable_id.pow_const (k - 1))).mul measurable_const)).mul
      (measurable_normMoment k (k + 1 / 2) ε))

theorem measurable_kinDensityMinimal (k : ℕ) (ε : ℝ) : Measurable (kinDensityMinimal k ε) :=
  (measurable_normMoment k (3 / 2) ε).add
    ((measurable_const.mul (measurable_id.pow_const (k - 1))).mul
      (measurable_normMoment k (k + 3 / 2) ε))

/-- Density of the kinetic coefficient for the operator
    `Δ_τ + F(Δ) + ε (v R + u K_ij K^ij) Δ^(k−1)`: the minimal density plus the
    first-order term in the extrinsic-curvature coupling,
    `6 u ε s^(3/2) Γ(3/2)⁻¹ ∫ q^(k−1/2) e^(−s F(q)) dq`. -/
noncomputable def kinDensity (k : ℕ) (u ε t : ℝ) : ℝ :=
  kinDensityMinimal k ε t
    + 6 * u * ε * t ^ (k - 1) * (Gamma (k + 1 / 2) / Gamma (3 / 2))
        * normMoment k (k + 1 / 2) ε t

/-- Second-order constant of the kinetic coefficient. -/
noncomputable def kinErr (k : ℕ) (u : ℝ) : ℝ :=
  kinErrMinimal k + 12 * |u| * momentA k * gammaRatio (k + 1 / 2) k

theorem kinDensity_zero (k : ℕ) (ε t : ℝ) : kinDensity k 0 ε t = kinDensityMinimal k ε t := by
  simp [kinDensity]

theorem kinDensity_bound {k : ℕ} (hk : 1 ≤ k) (u : ℝ) {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) :
    |kinDensity k u ε t
        - (1 - (momentB k - momentE k - 12 * u * momentA k) * ε * t ^ (k - 1))|
      ≤ kinErr k u * ε ^ 2 * t ^ (2 * k - 1 - 1) := by
  have h0 := kinDensityMinimal_bound hk hε ht
  have hk2 : (0 : ℝ) < k + 1 / 2 := by positivity
  have hb2 := (normMoment_bounds hk hk2 hε ht).1
  have hle := normMoment_le_one k hk2 hε ht
  have ha := (momentA_pos k).le
  rw [pow_two_k hk] at h0 ⊢
  unfold kinDensity kinErr
  rw [gamma_ratio_three_halves]
  have hp0 : 0 ≤ t ^ (k - 1) := pow_nonneg ht.le _
  have hx : 0 ≤ momentA k * ε * t ^ (k - 1) := by positivity
  have h1 : 0 ≤ 1 - normMoment k (k + 1 / 2) ε t := by linarith
  have h2 : 1 - normMoment k (k + 1 / 2) ε t ≤ gammaRatio (k + 1 / 2) k * ε * t ^ (k - 1) := by
    linarith
  have key : kinDensityMinimal k ε t
        + 6 * u * ε * t ^ (k - 1) * (2 * momentA k) * normMoment k (k + 1 / 2) ε t
        - (1 - (momentB k - momentE k - 12 * u * momentA k) * ε * t ^ (k - 1))
      = (kinDensityMinimal k ε t - (1 - (momentB k - momentE k) * ε * t ^ (k - 1)))
        - 12 * u * (momentA k * ε * t ^ (k - 1)) * (1 - normMoment k (k + 1 / 2) ε t) := by
    ring
  rw [key]
  have habs : |12 * u * (momentA k * ε * t ^ (k - 1)) * (1 - normMoment k (k + 1 / 2) ε t)|
      ≤ 12 * |u| * (momentA k * ε * t ^ (k - 1))
          * (gammaRatio (k + 1 / 2) k * ε * t ^ (k - 1)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg h1,
      abs_of_nonneg (show (0 : ℝ) ≤ 12 by norm_num)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  calc _ ≤ |kinDensityMinimal k ε t - (1 - (momentB k - momentE k) * ε * t ^ (k - 1))|
        + |12 * u * (momentA k * ε * t ^ (k - 1)) * (1 - normMoment k (k + 1 / 2) ε t)| :=
        abs_sub _ _
    _ ≤ kinErrMinimal k * ε ^ 2 * (t ^ (k - 1)) ^ 2
        + 12 * |u| * (momentA k * ε * t ^ (k - 1))
          * (gammaRatio (k + 1 / 2) k * ε * t ^ (k - 1)) := add_le_add h0 habs
    _ = _ := by ring

theorem measurable_kinDensity (k : ℕ) (u ε : ℝ) : Measurable (kinDensity k u ε) :=
  (measurable_kinDensityMinimal k ε).add
    ((((measurable_const.mul (measurable_id.pow_const (k - 1))).mul measurable_const)).mul
      (measurable_normMoment k (k + 1 / 2) ε))

/-- Kinetic coefficient for the regulator weight `w`: `b₂` in units of
    `1 / (12 (4π)²)`. -/
noncomputable def kinCoeff (w : ℝ → ℝ) (k : ℕ) (u ε : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), w t * kinDensity k u ε t

/-- Squared speed of transverse-traceless modes of the induced action,
    `−b₁ / b₂`: gradient over kinetic coefficient. That this ratio is the
    squared speed is the quadratic action of the tensor modes and is an
    input. -/
noncomputable def inducedSpeedSq (w : ℝ → ℝ) (k : ℕ) (v u ε : ℝ) : ℝ :=
  gradCoeff w k v ε / kinCoeff w k u ε

/-! ## 5. The coefficients to first order -/

/-- The gradient coefficient is `m₁ − a_k (1 + 12 v) m_k ε` up to an explicit
    multiple of `ε²`. -/
theorem gradCoeff_expansion {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ}
    (hw0 : ∀ t, 0 < t → 0 ≤ w t) (h1 : IntegrableOn w (Ioi 0))
    (h2 : IntegrableOn (fun t => t ^ (2 * k - 1 - 1) * w t) (Ioi 0))
    (v : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    |gradCoeff w k v ε
        - (invMoment 1 w - momentA k * (1 + 12 * v) * invMoment k w * ε)|
      ≤ gradErr k v * invMoment (2 * k - 1) w * ε ^ 2 := by
  have h := integral_weight_mul_sub_le hk (c := momentA k * (1 + 12 * v) * ε)
    (e := gradErr k v * ε ^ 2) hw0 (measurable_gradDensity k v ε) h1 h2
    (fun t ht => gradDensity_bound hk v hε ht)
  have e1 : invMoment 1 w - momentA k * (1 + 12 * v) * invMoment k w * ε
      = invMoment 1 w - momentA k * (1 + 12 * v) * ε * invMoment k w := by ring
  have e2 : gradErr k v * invMoment (2 * k - 1) w * ε ^ 2
      = gradErr k v * ε ^ 2 * invMoment (2 * k - 1) w := by ring
  rw [e1, e2]
  exact h

/-- The kinetic coefficient is `m₁ − (B_k − E_k − 12 u a_k) m_k ε` up to an explicit
    multiple of `ε²`. -/
theorem kinCoeff_expansion {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ}
    (hw0 : ∀ t, 0 < t → 0 ≤ w t) (h1 : IntegrableOn w (Ioi 0))
    (h2 : IntegrableOn (fun t => t ^ (2 * k - 1 - 1) * w t) (Ioi 0))
    (u : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    |kinCoeff w k u ε
        - (invMoment 1 w - (momentB k - momentE k - 12 * u * momentA k) * invMoment k w * ε)|
      ≤ kinErr k u * invMoment (2 * k - 1) w * ε ^ 2 := by
  have h := integral_weight_mul_sub_le hk (c := (momentB k - momentE k - 12 * u * momentA k) * ε)
    (e := kinErr k u * ε ^ 2) hw0 (measurable_kinDensity k u ε) h1 h2
    (fun t ht => kinDensity_bound hk u hε ht)
  have e1 : invMoment 1 w - (momentB k - momentE k - 12 * u * momentA k) * invMoment k w * ε
      = invMoment 1 w - (momentB k - momentE k - 12 * u * momentA k) * ε * invMoment k w := by ring
  have e2 : kinErr k u * invMoment (2 * k - 1) w * ε ^ 2
      = kinErr k u * ε ^ 2 * invMoment (2 * k - 1) w := by ring
  rw [e1, e2]
  exact h

theorem gradCoeff_hasDerivWithinAt {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ}
    (hw0 : ∀ t, 0 < t → 0 ≤ w t) (h1 : IntegrableOn w (Ioi 0))
    (h2 : IntegrableOn (fun t => t ^ (2 * k - 1 - 1) * w t) (Ioi 0)) (v : ℝ) :
    gradCoeff w k v 0 = invMoment 1 w ∧
      HasDerivWithinAt (fun ε => gradCoeff w k v ε)
        (-(momentA k * (1 + 12 * v) * invMoment k w)) (Ici 0) 0 := by
  refine hasDerivWithinAt_of_quadratic_bound
    (C := gradErr k v * invMoment (2 * k - 1) w) fun x hx => ?_
  have h := gradCoeff_expansion hk hw0 h1 h2 v hx
  have e : invMoment 1 w + -(momentA k * (1 + 12 * v) * invMoment k w) * x
      = invMoment 1 w - momentA k * (1 + 12 * v) * invMoment k w * x := by ring
  rw [e]
  exact h

theorem kinCoeff_hasDerivWithinAt {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ}
    (hw0 : ∀ t, 0 < t → 0 ≤ w t) (h1 : IntegrableOn w (Ioi 0))
    (h2 : IntegrableOn (fun t => t ^ (2 * k - 1 - 1) * w t) (Ioi 0)) (u : ℝ) :
    kinCoeff w k u 0 = invMoment 1 w ∧
      HasDerivWithinAt (fun ε => kinCoeff w k u ε)
        (-((momentB k - momentE k - 12 * u * momentA k) * invMoment k w)) (Ici 0) 0 := by
  refine hasDerivWithinAt_of_quadratic_bound
    (C := kinErr k u * invMoment (2 * k - 1) w) fun x hx => ?_
  have h := kinCoeff_expansion hk hw0 h1 h2 u hx
  have e : invMoment 1 w + -((momentB k - momentE k - 12 * u * momentA k) * invMoment k w) * x
      = invMoment 1 w - (momentB k - momentE k - 12 * u * momentA k) * invMoment k w * x := by ring
  rw [e]
  exact h

/-! ## 6. The tensor speed to first order -/

/-- At `ε = 0` the normalised momentum integral is one. -/
theorem normMoment_zero (k : ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : normMoment k a 0 t = 1 := by
  have hD : t ^ a * Gamma a ≠ 0 := (mul_pos (rpow_pos_of_pos ht _) (Gamma_pos_of_pos ha)).ne'
  have h : bentMoment k a 0 t⁻¹ = moment a t⁻¹ := by simp [bentMoment, moment]
  unfold normMoment
  rw [h, moment_inv ha ht, div_self hD]

/-- A density equal to one on `t > 0` integrates to the first moment. -/
theorem integral_weight_mul_one {w D : ℝ → ℝ} (hD : ∀ t, 0 < t → D t = 1) :
    ∫ t in Ioi (0 : ℝ), w t * D t = invMoment 1 w := by
  unfold invMoment
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp [hD t ht]

/-- At `ε = 0` the gradient coefficient is the first moment, for every weight. -/
theorem gradCoeff_at_zero (w : ℝ → ℝ) (k : ℕ) (v : ℝ) : gradCoeff w k v 0 = invMoment 1 w :=
  integral_weight_mul_one fun t ht => by
    simp only [gradDensity, normMoment_zero k (show (0 : ℝ) < 1 / 2 by norm_num) ht]
    ring

/-- At `ε = 0` the kinetic coefficient is the first moment, for every weight. -/
theorem kinCoeff_at_zero (w : ℝ → ℝ) (k : ℕ) (u : ℝ) : kinCoeff w k u 0 = invMoment 1 w :=
  integral_weight_mul_one fun t ht => by
    simp only [kinDensity, kinDensityMinimal,
      normMoment_zero k (show (0 : ℝ) < 3 / 2 by norm_num) ht]
    ring

/-- At `ε = 0` the induced tensor speed is the matter speed, for every weight with
    nonzero first moment. -/
theorem inducedSpeedSq_zero (k : ℕ) {w : ℝ → ℝ} (h1 : invMoment 1 w ≠ 0) (v u : ℝ) :
    inducedSpeedSq w k v u 0 = 1 := by
  unfold inducedSpeedSq
  rw [gradCoeff_at_zero, kinCoeff_at_zero, div_self h1]

/-- **Exact dependence on the couplings.** At every `ε ≥ 0` the difference of the gradient and
    kinetic coefficients depends on `v` and `u` through `v + u` alone. The ratio does so only
    to first order in `ε`; where the kinetic coefficient is positive, the sign of
    `c_T² − 1` is a function of `v + u`. -/
theorem gradCoeff_sub_kinCoeff {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ} (h1 : IntegrableOn w (Ioi 0))
    (h2 : IntegrableOn (fun t => t ^ (2 * k - 1 - 1) * w t) (Ioi 0))
    (v u : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    gradCoeff w k v ε - kinCoeff w k u ε
      = gradCoeff w k 0 ε - kinCoeff w k 0 ε
        - 12 * momentA k * (v + u) * ε
          * ∫ t in Ioi (0 : ℝ), w t * (t ^ (k - 1) * normMoment k (k + 1 / 2) ε t) := by
  have hkm := integrableOn_mid_moment hk h1 h2
  have hN : ∀ {a : ℝ}, 0 < a → ∀ j : ℕ, IntegrableOn (fun t => t ^ j * w t) (Ioi 0) →
      IntegrableOn (fun t => w t * (t ^ j * normMoment k a ε t)) (Ioi 0) := by
    intro a ha j hj
    refine Integrable.mono' hj.norm (h1.aestronglyMeasurable.mul
      ((continuous_pow j).measurable.mul (measurable_normMoment k a ε)).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have h0 := normMoment_nonneg k ha ht ε
    have hle := normMoment_le_one k ha hε ht
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg h0]
    calc ‖w t‖ * (‖t ^ j‖ * normMoment k a ε t) ≤ ‖w t‖ * (‖t ^ j‖ * 1) := by gcongr
      _ = ‖t ^ j‖ * ‖w t‖ := by ring
  have h1' : IntegrableOn (fun t : ℝ => t ^ 0 * w t) (Ioi 0) := by simpa using h1
  have i1 := hN (show (0 : ℝ) < 1 / 2 by norm_num) 0 h1'
  have i3 := hN (show (0 : ℝ) < 3 / 2 by norm_num) 0 h1'
  have iE := hN (show (0 : ℝ) < k + 3 / 2 by positivity) (k - 1) hkm
  have iX := hN (show (0 : ℝ) < k + 1 / 2 by positivity) (k - 1) hkm
  have hg : ∀ v : ℝ, gradCoeff w k v ε
      = (∫ t in Ioi (0 : ℝ), w t * (t ^ 0 * normMoment k (1 / 2) ε t))
        - 12 * momentA k * v * ε
          * ∫ t in Ioi (0 : ℝ), w t * (t ^ (k - 1) * normMoment k (k + 1 / 2) ε t) := by
    intro v
    rw [← integral_const_mul, ← integral_sub i1 (iX.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [gradDensity, gamma_ratio_three_halves]
    ring
  have hq : ∀ u : ℝ, kinCoeff w k u ε
      = (∫ t in Ioi (0 : ℝ), w t * (t ^ 0 * normMoment k (3 / 2) ε t))
        + ε * momentE k
          * (∫ t in Ioi (0 : ℝ), w t * (t ^ (k - 1) * normMoment k (k + 3 / 2) ε t))
        + 12 * momentA k * u * ε
          * ∫ t in Ioi (0 : ℝ), w t * (t ^ (k - 1) * normMoment k (k + 1 / 2) ε t) := by
    intro u
    have hs := integral_add (i3.add (iE.const_mul (ε * momentE k)))
      (iX.const_mul (12 * momentA k * u * ε))
    have hs' := integral_add i3 (iE.const_mul (ε * momentE k))
    simp only [Pi.add_apply] at hs
    rw [← integral_const_mul, ← integral_const_mul, ← hs', ← hs]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [kinDensity, kinDensityMinimal, gamma_ratio_three_halves]
    ring
  rw [hg v, hg 0, hq u, hq 0]
  ring

/-- **First-order tensor speed from the proper-time integrals.** For a
    non-negative regulator weight with positive first moment and finite
    moment of order `2k − 1`, the ratio of the gradient and kinetic
    coefficients has right derivative
    `(κ_k − 12 (v + u) a_k / k) · k m_k / m₁` at `ε = 0`: to first
    order the two couplings enter through their sum. -/
theorem inducedSpeedSq_hasDerivWithinAt {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ}
    (hw0 : ∀ t, 0 < t → 0 ≤ w t)
    (h2 : IntegrableOn (fun t => t ^ (2 * k - 1 - 1) * w t) (Ioi 0))
    (h1pos : 0 < invMoment 1 w) (v u : ℝ) :
    HasDerivWithinAt (fun ε => inducedSpeedSq w k v u ε)
      (scalarCompletionCoeff k (v + u) * (k * invMoment k w / invMoment 1 w)) (Ici 0) 0 := by
  have h1 := integrableOn_of_invMoment_one_pos h1pos
  obtain ⟨g0, gd⟩ := gradCoeff_hasDerivWithinAt hk hw0 h1 h2 v
  obtain ⟨k0, kd⟩ := kinCoeff_hasDerivWithinAt hk hw0 h1 h2 u
  have hd := gd.div kd (by rw [k0]; exact h1pos.ne')
  rw [g0, k0] at hd
  have hk0 : k ≠ 0 := by omega
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  have hm := h1pos.ne'
  show HasDerivWithinAt ((fun ε => gradCoeff w k v ε) / fun ε => kinCoeff w k u ε) _ _ _
  refine hd.congr_deriv ?_
  unfold scalarCompletionCoeff
  rw [← moment_combination_eq k hk0]
  field_simp
  ring

theorem sharp_nonneg (t : ℝ) : 0 ≤ sharp t := by
  unfold sharp
  exact indicator_nonneg (fun _ _ => zero_le_one) t

theorem integrableOn_pow_mul_sharp (j : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ j * sharp t) (Ioi 0) := by
  have hfun : (fun t : ℝ => t ^ j * sharp t) = (Iic (1 : ℝ)).indicator (fun t => t ^ j) := by
    funext t
    unfold sharp
    by_cases ht : t ∈ Iic (1 : ℝ) <;> simp [ht]
  rw [hfun, IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
  exact (continuous_pow j).integrableOn_Ioc

/-- **Sharp cutoff.** The first-order coefficient derived from the integrals
    is `scalarCompletionCoeff k (v + u)`. -/
theorem inducedSpeedSq_sharp_hasDerivWithinAt {k : ℕ} (hk : 1 ≤ k) (v u : ℝ) :
    HasDerivWithinAt (fun ε => inducedSpeedSq sharp k v u ε)
      (scalarCompletionCoeff k (v + u)) (Ici 0) 0 := by
  have h1 : (0 : ℝ) < invMoment 1 sharp := by rw [invMoment_sharp le_rfl]; norm_num
  have h := inducedSpeedSq_hasDerivWithinAt hk (fun t _ => sharp_nonneg t)
    (integrableOn_pow_mul_sharp (2 * k - 1 - 1)) h1 v u
  rw [invMoment_sharp le_rfl, invMoment_sharp hk] at h
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine h.congr_deriv ?_
  push_cast
  field_simp

/-- Sharp cutoff, minimal completion: the coefficient is `tensorSpeedCoeff k`. -/
theorem inducedSpeedSq_sharp_minimal_hasDerivWithinAt {k : ℕ} (hk : 1 ≤ k) :
    HasDerivWithinAt (fun ε => inducedSpeedSq sharp k 0 0 ε)
      (tensorSpeedCoeff k) (Ici 0) 0 := by
  have h := inducedSpeedSq_sharp_hasDerivWithinAt hk 0 0
  rwa [add_zero, scalarCompletionCoeff_minimal] at h

/-- **Regulator shape.** In the variable `y = m₁^(k−1) ε`, which is
    `(Λ_eff / M)^(2k−2)` for the cutoff scale `Λ_eff² = m₁ Λ²` that
    normalises the leading coefficient, the first-order coefficient is the
    sharp-cutoff one times `shapeFactor k w`. -/
theorem inducedSpeedSq_rescaled_hasDerivWithinAt {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ}
    (hw0 : ∀ t, 0 < t → 0 ≤ w t)
    (h2 : IntegrableOn (fun t => t ^ (2 * k - 1 - 1) * w t) (Ioi 0))
    (h1pos : 0 < invMoment 1 w) (v u : ℝ) :
    HasDerivWithinAt (fun y => inducedSpeedSq w k v u (y / invMoment 1 w ^ (k - 1)))
      (shapedCoeff (scalarCompletionCoeff k (v + u)) k w) (Ici 0) 0 := by
  have h := inducedSpeedSq_hasDerivWithinAt hk hw0 h2 h1pos v u
  set c := invMoment 1 w ^ (k - 1) with hcdef
  have hc : 0 < c := pow_pos h1pos _
  have hinner : HasDerivWithinAt (fun y : ℝ => y / c) (1 / c) (Ici 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).div_const _).hasDerivWithinAt
  have hmaps : MapsTo (fun y : ℝ => y / c) (Ici 0) (Ici 0) :=
    fun y hy => div_nonneg hy hc.le
  have h' : HasDerivWithinAt (fun ε => inducedSpeedSq w k v u ε)
      (scalarCompletionCoeff k (v + u) * (k * invMoment k w / invMoment 1 w)) (Ici 0)
      ((0 : ℝ) / c) := by
    rw [zero_div]
    exact h
  have hcomp : HasDerivWithinAt
      ((fun ε => inducedSpeedSq w k v u ε) ∘ fun y : ℝ => y / c)
      (scalarCompletionCoeff k (v + u) * (k * invMoment k w / invMoment 1 w) * (1 / c))
      (Ici 0) 0 := HasDerivWithinAt.comp 0 h' hinner hmaps
  refine hcomp.congr_deriv ?_
  have hm := h1pos.ne'
  have hpow : invMoment 1 w ^ k = c * invMoment 1 w := by
    rw [hcdef, ← pow_succ]
    congr 1
    omega
  unfold shapedCoeff shapeFactor
  rw [hpow]
  field_simp

/-! ## 7. The Dirac loop -/

/-- `∫₀^∞ q^(2k−1/2) e^(−s F(q)) / (1 + ε q^(k−1)) dq`: the momentum integral
    of the `q³ g′²` term of the Dirac kinetic density, where
    `g² = F/q = 1 + ε q^(k−1)`. -/
noncomputable def denMoment (k : ℕ) (ε s : ℝ) : ℝ :=
  ∫ q in Ioi (0 : ℝ),
    q ^ ((2 * k : ℕ) + 1 / 2 - 1 : ℝ) * exp (-(s * (q + ε * q ^ k))) / (1 + ε * q ^ (k - 1))

/-- `denMoment` at `s = 1/t`, divided by `t^(2k+1/2) Γ(2k+1/2)`. -/
noncomputable def normDen (k : ℕ) (ε t : ℝ) : ℝ :=
  denMoment k ε t⁻¹ / (t ^ ((2 * k : ℕ) + 1 / 2 : ℝ) * Gamma ((2 * k : ℕ) + 1 / 2))

theorem denMoment_nonneg (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ) : 0 ≤ denMoment k ε s :=
  setIntegral_nonneg measurableSet_Ioi fun q hq => by
    have hq0 : (0 : ℝ) < q := hq
    have : 0 < 1 + ε * q ^ (k - 1) := by positivity
    exact div_nonneg (mul_nonneg (rpow_nonneg hq0.le _) (exp_pos _).le) this.le

theorem denMoment_le_moment (k : ℕ) {ε s : ℝ} (hε : 0 ≤ ε) (hs : 0 < s) :
    denMoment k ε s ≤ moment ((2 * k : ℕ) + 1 / 2) s := by
  have ha : (0 : ℝ) < (2 * k : ℕ) + 1 / 2 := by positivity
  have hpt : ∀ q ∈ Ioi (0 : ℝ),
      q ^ ((2 * k : ℕ) + 1 / 2 - 1 : ℝ) * exp (-(s * (q + ε * q ^ k))) / (1 + ε * q ^ (k - 1))
        ≤ q ^ ((2 * k : ℕ) + 1 / 2 - 1 : ℝ) * exp (-(s * q)) := by
    intro q hq
    have hq0 : (0 : ℝ) < q := hq
    have hden : 1 ≤ 1 + ε * q ^ (k - 1) := by
      have : 0 ≤ ε * q ^ (k - 1) := by positivity
      linarith
    have hp : 0 ≤ q ^ ((2 * k : ℕ) + 1 / 2 - 1 : ℝ) := rpow_nonneg hq0.le _
    have hnum : q ^ ((2 * k : ℕ) + 1 / 2 - 1 : ℝ) * exp (-(s * (q + ε * q ^ k)))
        ≤ q ^ ((2 * k : ℕ) + 1 / 2 - 1 : ℝ) * exp (-(s * q)) := by
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hp
      have : 0 ≤ s * (ε * q ^ k) := by positivity
      linarith
    have hnn : 0 ≤ q ^ ((2 * k : ℕ) + 1 / 2 - 1 : ℝ) * exp (-(s * (q + ε * q ^ k))) :=
      mul_nonneg hp (exp_pos _).le
    exact (div_le_self hnn hden).trans hnum
  have hint : IntegrableOn (fun q : ℝ =>
      q ^ ((2 * k : ℕ) + 1 / 2 - 1 : ℝ) * exp (-(s * (q + ε * q ^ k)))
        / (1 + ε * q ^ (k - 1))) (Ioi 0) := by
    refine Integrable.mono' (integrableOn_moment ha hs) ?_ ?_
    · exact (by fun_prop : Measurable fun q : ℝ =>
        q ^ ((2 * k : ℕ) + 1 / 2 - 1 : ℝ) * exp (-(s * (q + ε * q ^ k)))
          / (1 + ε * q ^ (k - 1))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun q hq => ?_)
      have hq0 : (0 : ℝ) < q := hq
      have hpos : 0 < 1 + ε * q ^ (k - 1) := by positivity
      rw [Real.norm_of_nonneg (div_nonneg
        (mul_nonneg (rpow_nonneg hq0.le _) (exp_pos _).le) hpos.le)]
      exact hpt q hq
  exact setIntegral_mono_on hint (integrableOn_moment ha hs) measurableSet_Ioi hpt

theorem normDen_nonneg (k : ℕ) {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) : 0 ≤ normDen k ε t :=
  div_nonneg (denMoment_nonneg k hε _)
    (mul_nonneg (rpow_nonneg ht.le _) (Gamma_pos_of_pos (by positivity)).le)

theorem normDen_le_one (k : ℕ) {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) : normDen k ε t ≤ 1 := by
  have ha : (0 : ℝ) < (2 * k : ℕ) + 1 / 2 := by positivity
  have hD : 0 < t ^ ((2 * k : ℕ) + 1 / 2 : ℝ) * Gamma ((2 * k : ℕ) + 1 / 2) :=
    mul_pos (rpow_pos_of_pos ht _) (Gamma_pos_of_pos ha)
  unfold normDen
  rw [div_le_one hD, ← moment_inv ha ht]
  exact denMoment_le_moment k hε (inv_pos.mpr ht)

theorem measurable_normDen (k : ℕ) (ε : ℝ) : Measurable (normDen k ε) := by
  have hf : StronglyMeasurable (fun p : ℝ × ℝ =>
      p.2 ^ ((2 * k : ℕ) + 1 / 2 - 1 : ℝ) * exp (-(p.1⁻¹ * (p.2 + ε * p.2 ^ k)))
        / (1 + ε * p.2 ^ (k - 1))) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ =>
      p.2 ^ ((2 * k : ℕ) + 1 / 2 - 1 : ℝ) * exp (-(p.1⁻¹ * (p.2 + ε * p.2 ^ k)))
        / (1 + ε * p.2 ^ (k - 1))).stronglyMeasurable
  have hm : Measurable fun t : ℝ => denMoment k ε t⁻¹ :=
    (hf.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
  unfold normDen
  fun_prop

/-- `Γ(k + 3/2) / Γ(5/2)`. -/
noncomputable def rho (k : ℕ) : ℝ := Gamma (k + 3 / 2) / Gamma (5 / 2)

/-- Density of the kinetic coefficient of the Dirac loop for
    `γ⁰∇_τ + i D̸₃ g(D̸₃²)`, `q g(q)² = F(q)`, at `s = 1/t`, normalised to one
    at `ε = 0`: `72 s^(1/2) Γ(5/2)⁻¹ ∫ q^(1/2) e^(−sF) [(s²/2)(q g²/12 +
    (2/15) q² (g g′ + q g′²)) − (s³/90) q² F′²] dq`, written term by term with
    `g² = 1 + ε q^(k−1)`, `g g′ = ε (k−1) q^(k−2) / 2`,
    `g′² = ε² (k−1)² q^(2k−4) / (4 g²)` and `F′ = 1 + k ε q^(k−1)`. -/
noncomputable def diracKinDensity (k : ℕ) (ε t : ℝ) : ℝ :=
  3 * normMoment k (5 / 2) ε t
    + (3 + 12 / 5 * ((k : ℝ) - 1)) * rho k * ε * t ^ (k - 1) * normMoment k (k + 3 / 2) ε t
    + 6 / 5 * ((k : ℝ) - 1) ^ 2 * (Gamma ((2 * k : ℕ) + 1 / 2) / Gamma (5 / 2))
        * ε ^ 2 * t ^ (2 * k - 1 - 1) * normDen k ε t
    - 2 * normMoment k (7 / 2) ε t
    - 8 / 5 * k * (k + 3 / 2) * rho k * ε * t ^ (k - 1) * normMoment k (k + 5 / 2) ε t
    - 4 / 5 * (k : ℝ) ^ 2 * (Gamma ((2 * k : ℕ) + 3 / 2) / Gamma (5 / 2))
        * ε ^ 2 * t ^ (2 * k - 1 - 1) * normMoment k ((2 * k : ℕ) + 3 / 2) ε t

/-- Second-order constant of the Dirac kinetic coefficient. -/
noncomputable def diracKinErr (k : ℕ) : ℝ :=
  3 * (gammaRatio (5 / 2) (2 * k) / 2)
    + (3 + 12 / 5 * ((k : ℝ) - 1)) * rho k * gammaRatio (k + 3 / 2) k
    + 6 / 5 * ((k : ℝ) - 1) ^ 2 * (Gamma ((2 * k : ℕ) + 1 / 2) / Gamma (5 / 2))
    + 2 * (gammaRatio (7 / 2) (2 * k) / 2)
    + 8 / 5 * k * (k + 3 / 2) * rho k * gammaRatio (k + 5 / 2) k
    + 4 / 5 * (k : ℝ) ^ 2 * (Gamma ((2 * k : ℕ) + 3 / 2) / Gamma (5 / 2))

theorem rho_pos (k : ℕ) : 0 < rho k :=
  div_pos (Gamma_pos_of_pos (by positivity)) (Gamma_pos_of_pos (by norm_num))

/-- The first-order terms of the Dirac kinetic density combine to
    `diracKineticMoment k`. -/
theorem dirac_first_order_combination (k : ℕ) :
    3 * gammaRatio (5 / 2) k - (3 + 12 / 5 * ((k : ℝ) - 1)) * rho k
        - 2 * gammaRatio (7 / 2) k + 8 / 5 * k * (k + 3 / 2) * rho k
      = diracKineticMoment k := by
  have hG : 0 < Gamma (1 / 2 : ℝ) := Gamma_pos_of_pos (by norm_num)
  have h32 : Gamma (3 / 2 : ℝ) = 1 / 2 * Gamma (1 / 2) := by
    have h := Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
    rwa [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h
  have h52 : Gamma (5 / 2 : ℝ) = 3 / 4 * Gamma (1 / 2) := by
    have h := Gamma_add_one (s := (3 / 2 : ℝ)) (by norm_num)
    rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, h32] at h
    rw [h]; ring
  have h72 : Gamma (7 / 2 : ℝ) = 15 / 8 * Gamma (1 / 2) := by
    have h := Gamma_add_one (s := (5 / 2 : ℝ)) (by norm_num)
    rw [show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num, h52] at h
    rw [h]; ring
  have hk1 : Gamma (5 / 2 + (k : ℝ)) = (k + 3 / 2) * Gamma (k + 3 / 2) := by
    have h := Gamma_add_one (s := (k : ℝ) + 3 / 2) (by positivity)
    rw [show (k : ℝ) + 3 / 2 + 1 = 5 / 2 + k by ring] at h
    exact h
  have hk2 : Gamma (7 / 2 + (k : ℝ)) = (k + 5 / 2) * ((k + 3 / 2) * Gamma (k + 3 / 2)) := by
    have h := Gamma_add_one (s := (5 / 2 : ℝ) + k) (by positivity)
    rw [show (5 / 2 : ℝ) + k + 1 = 7 / 2 + k by ring, hk1] at h
    exact h.trans (by ring)
  unfold gammaRatio rho diracKineticMoment
  rw [hk1, hk2, h52, h72]
  field_simp
  ring

private theorem dirac_alg {N1 N2 N3 N4 N5 Rn γ1 γ3 c1 c3 r2 r4 A2 A3 A4 A5 e p : ℝ}
    (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3) (hA4 : 0 ≤ A4) (hA5 : 0 ≤ A5)
    (he : 0 ≤ e) (hp : 0 ≤ p)
    (h1l : 1 - γ1 * e * p ≤ N1) (h1u : N1 ≤ 1 - γ1 * e * p + c1 / 2 * e ^ 2 * p ^ 2)
    (h3l : 1 - γ3 * e * p ≤ N3) (h3u : N3 ≤ 1 - γ3 * e * p + c3 / 2 * e ^ 2 * p ^ 2)
    (h2l : 1 - r2 * e * p ≤ N2) (h2u : N2 ≤ 1)
    (h4l : 1 - r4 * e * p ≤ N4) (h4u : N4 ≤ 1)
    (h5l : 0 ≤ N5) (h5u : N5 ≤ 1) (hRl : 0 ≤ Rn) (hRu : Rn ≤ 1) :
    |3 * N1 + A2 * e * p * N2 + A3 * e ^ 2 * p ^ 2 * Rn - 2 * N3
        - A4 * e * p * N4 - A5 * e ^ 2 * p ^ 2 * N5
        - (1 - (3 * γ1 - A2 - 2 * γ3 + A4) * e * p)|
      ≤ (3 * (c1 / 2) + A2 * r2 + A3 + 2 * (c3 / 2) + A4 * r4 + A5) * e ^ 2 * p ^ 2 := by
  have hep : 0 ≤ e * p := mul_nonneg he hp
  have he2 : 0 ≤ e ^ 2 * p ^ 2 := by positivity
  have u2l : 0 ≤ A2 * (e * p) * (1 - N2) := mul_nonneg (mul_nonneg hA2 hep) (by linarith)
  have u2u : A2 * (e * p) * (1 - N2) ≤ A2 * (e * p) * (r2 * e * p) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA2 hep)
  have u3l : 0 ≤ A3 * (e ^ 2 * p ^ 2) * Rn := mul_nonneg (mul_nonneg hA3 he2) hRl
  have u3u : A3 * (e ^ 2 * p ^ 2) * Rn ≤ A3 * (e ^ 2 * p ^ 2) * 1 :=
    mul_le_mul_of_nonneg_left hRu (mul_nonneg hA3 he2)
  have u5l : 0 ≤ A4 * (e * p) * (1 - N4) := mul_nonneg (mul_nonneg hA4 hep) (by linarith)
  have u5u : A4 * (e * p) * (1 - N4) ≤ A4 * (e * p) * (r4 * e * p) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA4 hep)
  have u6l : 0 ≤ A5 * (e ^ 2 * p ^ 2) * N5 := mul_nonneg (mul_nonneg hA5 he2) h5l
  have u6u : A5 * (e ^ 2 * p ^ 2) * N5 ≤ A5 * (e ^ 2 * p ^ 2) * 1 :=
    mul_le_mul_of_nonneg_left h5u (mul_nonneg hA5 he2)
  rw [abs_le]
  constructor <;> linarith

theorem diracKinDensity_bound {k : ℕ} (hk : 1 ≤ k) {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) :
    |diracKinDensity k ε t - (1 - diracKineticMoment k * ε * t ^ (k - 1))|
      ≤ diracKinErr k * ε ^ 2 * t ^ (2 * k - 1 - 1) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hb1 := normMoment_bounds hk (a := 5 / 2) (by norm_num) hε ht
  have hb3 := normMoment_bounds hk (a := 7 / 2) (by norm_num) hε ht
  have ha2 : (0 : ℝ) < k + 3 / 2 := by positivity
  have ha4 : (0 : ℝ) < k + 5 / 2 := by positivity
  have ha5 : (0 : ℝ) < (2 * k : ℕ) + 3 / 2 := by positivity
  have hρ := (rho_pos k).le
  have hA2 : 0 ≤ (3 + 12 / 5 * ((k : ℝ) - 1)) * rho k :=
    mul_nonneg (by nlinarith) hρ
  have hA3 : 0 ≤ 6 / 5 * ((k : ℝ) - 1) ^ 2
      * (Gamma ((2 * k : ℕ) + 1 / 2 : ℝ) / Gamma (5 / 2)) :=
    mul_nonneg (by positivity)
      (div_nonneg (Gamma_pos_of_pos (by positivity)).le (Gamma_pos_of_pos (by norm_num)).le)
  have hA4 : 0 ≤ 8 / 5 * (k : ℝ) * (k + 3 / 2) * rho k := by positivity
  have hA5 : 0 ≤ 4 / 5 * (k : ℝ) ^ 2
      * (Gamma ((2 * k : ℕ) + 3 / 2 : ℝ) / Gamma (5 / 2)) :=
    mul_nonneg (by positivity)
      (div_nonneg (Gamma_pos_of_pos (by positivity)).le (Gamma_pos_of_pos (by norm_num)).le)
  rw [pow_two_k hk] at hb1 hb3
  have h := dirac_alg hA2 hA3 hA4 hA5 hε (pow_nonneg ht.le (k - 1))
    hb1.1 hb1.2 hb3.1 hb3.2
    (normMoment_bounds hk ha2 hε ht).1 (normMoment_le_one k ha2 hε ht)
    (normMoment_bounds hk ha4 hε ht).1 (normMoment_le_one k ha4 hε ht)
    (normMoment_nonneg k ha5 ht ε) (normMoment_le_one k ha5 hε ht)
    (normDen_nonneg k hε ht) (normDen_le_one k hε ht)
  rw [dirac_first_order_combination] at h
  unfold diracKinDensity diracKinErr
  rw [pow_two_k hk]
  exact h

theorem measurable_diracKinDensity (k : ℕ) (ε : ℝ) : Measurable (diracKinDensity k ε) :=
  (((((measurable_const.mul (measurable_normMoment k (5 / 2) ε)).add
    ((measurable_const.mul (measurable_id.pow_const (k - 1))).mul
      (measurable_normMoment k (k + 3 / 2) ε))).add
    ((measurable_const.mul (measurable_id.pow_const (2 * k - 1 - 1))).mul
      (measurable_normDen k ε))).sub
    (measurable_const.mul (measurable_normMoment k (7 / 2) ε))).sub
    ((measurable_const.mul (measurable_id.pow_const (k - 1))).mul
      (measurable_normMoment k (k + 5 / 2) ε))).sub
    ((measurable_const.mul (measurable_id.pow_const (2 * k - 1 - 1))).mul
      (measurable_normMoment k ((2 * k : ℕ) + 3 / 2) ε))

/-- Kinetic coefficient of the Dirac loop for the weight `w`, in units of its
    Lorentz-invariant value at unit first moment. -/
noncomputable def diracKinCoeff (w : ℝ → ℝ) (k : ℕ) (ε : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), w t * diracKinDensity k ε t

/-- Squared tensor speed induced by the Dirac loop whose higher-derivative
    function acts on `D̸₃² − η R/4`. The gradient density is the scalar one
    with the curvature coupling `v = η (k − 1) / 2`: the term of `H²` linear in
    the curvature is `−(η R / 4)(F′ − F/q)`, with
    `F′ − F/q = (k − 1) ε q^(k−1)`, and the curvature coefficient of the spinor
    trace is `−1/2` per component of the scalar one. -/
noncomputable def diracInducedSpeedSq (w : ℝ → ℝ) (k : ℕ) (η ε : ℝ) : ℝ :=
  gradCoeff w k (η * ((k : ℝ) - 1) / 2) ε / diracKinCoeff w k ε

/-- The Dirac kinetic coefficient is `m₁ − diracKineticMoment k · m_k ε` up
    to an explicit multiple of `ε²`. -/
theorem diracKinCoeff_expansion {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ}
    (hw0 : ∀ t, 0 < t → 0 ≤ w t) (h1 : IntegrableOn w (Ioi 0))
    (h2 : IntegrableOn (fun t => t ^ (2 * k - 1 - 1) * w t) (Ioi 0))
    {ε : ℝ} (hε : 0 ≤ ε) :
    |diracKinCoeff w k ε - (invMoment 1 w - diracKineticMoment k * invMoment k w * ε)|
      ≤ diracKinErr k * invMoment (2 * k - 1) w * ε ^ 2 := by
  have h := integral_weight_mul_sub_le hk (c := diracKineticMoment k * ε)
    (e := diracKinErr k * ε ^ 2) hw0 (measurable_diracKinDensity k ε) h1 h2
    (fun t ht => diracKinDensity_bound hk hε ht)
  have e1 : invMoment 1 w - diracKineticMoment k * invMoment k w * ε
      = invMoment 1 w - diracKineticMoment k * ε * invMoment k w := by ring
  have e2 : diracKinErr k * invMoment (2 * k - 1) w * ε ^ 2
      = diracKinErr k * ε ^ 2 * invMoment (2 * k - 1) w := by ring
  rw [e1, e2]
  exact h

theorem diracKinCoeff_hasDerivWithinAt {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ}
    (hw0 : ∀ t, 0 < t → 0 ≤ w t) (h1 : IntegrableOn w (Ioi 0))
    (h2 : IntegrableOn (fun t => t ^ (2 * k - 1 - 1) * w t) (Ioi 0)) :
    diracKinCoeff w k 0 = invMoment 1 w ∧
      HasDerivWithinAt (fun ε => diracKinCoeff w k ε)
        (-(diracKineticMoment k * invMoment k w)) (Ici 0) 0 := by
  refine hasDerivWithinAt_of_quadratic_bound
    (C := diracKinErr k * invMoment (2 * k - 1) w) fun x hx => ?_
  have h := diracKinCoeff_expansion hk hw0 h1 h2 hx
  have e : invMoment 1 w + -(diracKineticMoment k * invMoment k w) * x
      = invMoment 1 w - diracKineticMoment k * invMoment k w * x := by ring
  rw [e]
  exact h

/-- **First-order tensor speed of the Dirac loop from the proper-time
    integrals.** The right derivative at `ε = 0` is
    `(κᴰ_k − 6 η (k − 1) a_k / k) · k m_k / m₁`. -/
theorem diracInducedSpeedSq_hasDerivWithinAt {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ}
    (hw0 : ∀ t, 0 < t → 0 ≤ w t)
    (h2 : IntegrableOn (fun t => t ^ (2 * k - 1 - 1) * w t) (Ioi 0))
    (h1pos : 0 < invMoment 1 w) (η : ℝ) :
    HasDerivWithinAt (fun ε => diracInducedSpeedSq w k η ε)
      (diracCompletionCoeff k η * (k * invMoment k w / invMoment 1 w)) (Ici 0) 0 := by
  have h1 := integrableOn_of_invMoment_one_pos h1pos
  obtain ⟨g0, gd⟩ := gradCoeff_hasDerivWithinAt hk hw0 h1 h2 (η * ((k : ℝ) - 1) / 2)
  obtain ⟨k0, kd⟩ := diracKinCoeff_hasDerivWithinAt hk hw0 h1 h2
  have hd := gd.div kd (by rw [k0]; exact h1pos.ne')
  rw [g0, k0] at hd
  have hk0 : k ≠ 0 := by omega
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  have hm := h1pos.ne'
  show HasDerivWithinAt ((fun ε => gradCoeff w k (η * ((k : ℝ) - 1) / 2) ε)
    / fun ε => diracKinCoeff w k ε) _ _ _
  refine hd.congr_deriv ?_
  unfold diracCompletionCoeff
  rw [← dirac_moment_combination_eq k hk0]
  field_simp
  ring

/-- At `ε = 0` the Dirac kinetic coefficient is the first moment, for every weight. -/
theorem diracKinCoeff_at_zero (w : ℝ → ℝ) (k : ℕ) : diracKinCoeff w k 0 = invMoment 1 w :=
  integral_weight_mul_one fun t ht => by
    simp only [diracKinDensity, normMoment_zero k (show (0 : ℝ) < 5 / 2 by norm_num) ht,
      normMoment_zero k (show (0 : ℝ) < 7 / 2 by norm_num) ht]
    ring

/-- At `ε = 0` the tensor speed induced by the Dirac loop is the matter speed, for every
    weight with nonzero first moment. -/
theorem diracInducedSpeedSq_zero (k : ℕ) {w : ℝ → ℝ} (h1 : invMoment 1 w ≠ 0) (η : ℝ) :
    diracInducedSpeedSq w k η 0 = 1 := by
  unfold diracInducedSpeedSq
  rw [gradCoeff_at_zero, diracKinCoeff_at_zero, div_self h1]

/-- **Sharp cutoff, Dirac loop.** The first-order coefficient derived from
    the integrals is `diracCompletionCoeff k η`; at `η = 0` it is
    `diracSpeedCoeff k`. -/
theorem diracInducedSpeedSq_sharp_hasDerivWithinAt {k : ℕ} (hk : 1 ≤ k) (η : ℝ) :
    HasDerivWithinAt (fun ε => diracInducedSpeedSq sharp k η ε)
      (diracCompletionCoeff k η) (Ici 0) 0 := by
  have h1 : (0 : ℝ) < invMoment 1 sharp := by rw [invMoment_sharp le_rfl]; norm_num
  have h := diracInducedSpeedSq_hasDerivWithinAt hk (fun t _ => sharp_nonneg t)
    (integrableOn_pow_mul_sharp (2 * k - 1 - 1)) h1 η
  rw [invMoment_sharp le_rfl, invMoment_sharp hk] at h
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine h.congr_deriv ?_
  push_cast
  field_simp

/-- **Regulator shape, Dirac loop.** In the variable `y = m₁^(k−1) ε` the
    first-order coefficient is the sharp-cutoff one times `shapeFactor k w`. -/
theorem diracInducedSpeedSq_rescaled_hasDerivWithinAt {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ}
    (hw0 : ∀ t, 0 < t → 0 ≤ w t)
    (h2 : IntegrableOn (fun t => t ^ (2 * k - 1 - 1) * w t) (Ioi 0))
    (h1pos : 0 < invMoment 1 w) (η : ℝ) :
    HasDerivWithinAt (fun y => diracInducedSpeedSq w k η (y / invMoment 1 w ^ (k - 1)))
      (shapedCoeff (diracCompletionCoeff k η) k w) (Ici 0) 0 := by
  have h := diracInducedSpeedSq_hasDerivWithinAt hk hw0 h2 h1pos η
  set c := invMoment 1 w ^ (k - 1) with hcdef
  have hc : 0 < c := pow_pos h1pos _
  have hinner : HasDerivWithinAt (fun y : ℝ => y / c) (1 / c) (Ici 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).div_const _).hasDerivWithinAt
  have hmaps : MapsTo (fun y : ℝ => y / c) (Ici 0) (Ici 0) :=
    fun y hy => div_nonneg hy hc.le
  have h' : HasDerivWithinAt (fun ε => diracInducedSpeedSq w k η ε)
      (diracCompletionCoeff k η * (k * invMoment k w / invMoment 1 w)) (Ici 0)
      ((0 : ℝ) / c) := by
    rw [zero_div]
    exact h
  have hcomp : HasDerivWithinAt
      ((fun ε => diracInducedSpeedSq w k η ε) ∘ fun y : ℝ => y / c)
      (diracCompletionCoeff k η * (k * invMoment k w / invMoment 1 w) * (1 / c))
      (Ici 0) 0 := HasDerivWithinAt.comp 0 h' hinner hmaps
  refine hcomp.congr_deriv ?_
  have hm := h1pos.ne'
  have hpow : invMoment 1 w ^ k = c * invMoment 1 w := by
    rw [hcdef, ← pow_succ]
    congr 1
    omega
  unfold shapedCoeff shapeFactor
  rw [hpow]
  field_simp

/-! ## 8. The scalar densities in the form of the source -/

/-- `P_n(s) = Γ(n/2)⁻¹ ∫₀^∞ q^(n/2−1) e^(−s F(q)) dq` for `F(q) = q + ε q^k`
    (Nesterov and Solodukhin, Eq. (6.26)). -/
noncomputable def nsP (k : ℕ) (n ε s : ℝ) : ℝ :=
  (Gamma (n / 2))⁻¹ * ∫ q in Ioi (0 : ℝ), q ^ (n / 2 - 1) * exp (-(s * (q + ε * q ^ k)))

/-- `P̃_n(s) = Γ(n/2)⁻¹ ∫₀^∞ q^(n/2−1) F″(q) e^(−s F(q)) dq` with
    `F″(q) = ε k (k − 1) q^(k−2)` (same equation). -/
noncomputable def nsPtilde (k : ℕ) (n ε s : ℝ) : ℝ :=
  (Gamma (n / 2))⁻¹ * ∫ q in Ioi (0 : ℝ),
    q ^ (n / 2 - 1) * (ε * k * (k - 1) * q ^ (k - 2)) * exp (-(s * (q + ε * q ^ k)))

/-- The gradient density with no curvature coupling is `s^(1/2) P₁(s)`, that
    is `6 (4π)² s B₁(s)` of Eq. (6.25) at `d = 4`, at `s = 1/t`. -/
theorem gradDensity_eq_source (k : ℕ) (ε : ℝ) {t : ℝ} (ht : 0 < t) :
    gradDensity k 0 ε t = (t⁻¹) ^ (1 / 2 : ℝ) * nsP k 1 ε t⁻¹ := by
  have hG : 0 < Gamma (1 / 2 : ℝ) := Gamma_pos_of_pos (by norm_num)
  have hta : 0 < t ^ (1 / 2 : ℝ) := rpow_pos_of_pos ht _
  unfold gradDensity normMoment nsP bentMoment
  rw [inv_rpow ht.le]
  simp only [mul_zero, zero_mul, sub_zero]
  field_simp

/-- The minimal kinetic density is `s^(3/2) P₃(s) + s^(5/2) P̃₇(s)`, that is
    `−6 (4π)² s B₂(s)` of Eq. (6.25) at `d = 4`, at `s = 1/t`. -/
theorem kinDensityMinimal_eq_source {k : ℕ} (hk : 2 ≤ k) (ε : ℝ) {t : ℝ} (ht : 0 < t) :
    kinDensityMinimal k ε t
      = (t⁻¹) ^ (3 / 2 : ℝ) * nsP k 3 ε t⁻¹ + (t⁻¹) ^ (5 / 2 : ℝ) * nsPtilde k 7 ε t⁻¹ := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hG3 : 0 < Gamma (3 / 2 : ℝ) := Gamma_pos_of_pos (by norm_num)
  have hG7 : 0 < Gamma (7 / 2 : ℝ) := Gamma_pos_of_pos (by norm_num)
  have hGk : 0 < Gamma (((n + 2 : ℕ) : ℝ) + 3 / 2) := Gamma_pos_of_pos (by positivity)
  have ht3 : 0 < t ^ (3 / 2 : ℝ) := rpow_pos_of_pos ht _
  have ht5 : 0 < t ^ (5 / 2 : ℝ) := rpow_pos_of_pos ht _
  have htn : 0 < t ^ (n + 1) := pow_pos ht _
  have hint : ∫ q in Ioi (0 : ℝ), q ^ ((7 : ℝ) / 2 - 1)
        * (ε * ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * q ^ (n + 2 - 2))
        * exp (-(t⁻¹ * (q + ε * q ^ (n + 2))))
      = ε * ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)
        * bentMoment (n + 2) (((n + 2 : ℕ) : ℝ) + 3 / 2) ε t⁻¹ := by
    unfold bentMoment
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
    have hq0 : (0 : ℝ) < q := hq
    have hp : q ^ ((7 : ℝ) / 2 - 1) * q ^ (n + 2 - 2)
        = q ^ (((n + 2 : ℕ) : ℝ) + 3 / 2 - 1) := by
      rw [Nat.add_sub_cancel, rpow_mul_pow hq0]
      congr 1
      push_cast
      ring
    calc q ^ ((7 : ℝ) / 2 - 1)
          * (ε * ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * q ^ (n + 2 - 2))
          * exp (-(t⁻¹ * (q + ε * q ^ (n + 2))))
        = ε * ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)
          * ((q ^ ((7 : ℝ) / 2 - 1) * q ^ (n + 2 - 2))
            * exp (-(t⁻¹ * (q + ε * q ^ (n + 2))))) := by ring
      _ = _ := by rw [hp]
  have hpow : t ^ (((n + 2 : ℕ) : ℝ) + 3 / 2) = t ^ (n + 1) * t ^ (5 / 2 : ℝ) := by
    rw [← rpow_natCast t (n + 1), ← rpow_add ht]
    congr 1
    push_cast
    ring
  unfold kinDensityMinimal normMoment nsP nsPtilde momentE
  rw [hint, inv_rpow ht.le, inv_rpow ht.le, hpow]
  simp only [show n + 2 - 1 = n + 1 by omega]
  unfold bentMoment
  field_simp

end SKEFTHawking.ProperTimeExpansion
