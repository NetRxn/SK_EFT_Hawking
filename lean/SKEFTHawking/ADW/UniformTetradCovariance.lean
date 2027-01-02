import SKEFTHawking.KineticTetradPotential

/-!
# What a uniform tetrad potential can do about the vacuum energy

Let `V(e)` be the potential of a uniform tetrad `e`, an `n × n` matrix. A linear change of the
coordinates sends `e` to `e A` and multiplies the volume by `|det A|`. If the potential comes from
an action that is invariant under all such changes, then `V(e A) = |det A| V(e)`.

**Full covariance.**
* `CovariantPotential.eq_abs_det_mul` : a covariant potential is a cosmological term,
  `V(e) = V(1) |det e|`.
* `CovariantPotential.eq_zero_of_stationary` : if it is stationary under a rescaling of one
  invertible tetrad, it vanishes at every invertible tetrad. The vacuum energy is then absent, not
  cancelled. The scaling argument is the one Weinberg uses for the cosmological constant
  (Rev. Mod. Phys. 61, 1 (1989)).
* `DensitizedPotential.eq_zero_of_stationary` : the same for the coefficient of the kinetic term
  `ψ̄ E^μ_a σ^a ∂_μ ψ`, written without a separate volume factor. It carries the volume itself, and
  transforms as `E ↦ |det A| E (A⁻¹)ᵀ`.

**Covariance under volume-preserving changes only.** This is weaker, and it behaves differently.
* `exists_volume_potential_min_ne_zero` : a function of `|det e|` can have a global minimum with a
  nonzero value, taken only at `|det e| = 1`, and no volume-preserving shear costs anything. So a
  nonzero value at a stationary point does not by itself force a mass for the tensor mode.

**A term `c tr(eᵀ e)`.**
* `contact_add_volume_shear_lt` : next to any function of `det e`, such a term with `c > 0` makes
  the shears `C diag(x, x⁻¹, 1, 1)`, `x ≠ 1`, which keep the volume, cost energy.
* `KineticTetradPotential.potential_minimizer_le_uniformPotential` : an extension of the potential of
  `KineticTetradPotential` to every shape. That module fixes the auxiliary-field term only on
  multiples of the identity, as `C² / (2G)`. Here it is taken to be `tr(eᵀ e) / (8G)`, which is an
  input. These results therefore apply to the four-fermion model only, where completing the square
  in the bilinears gives a term of this form. They do not cover a contact term that depends on the
  volume alone. An example is `|det e|^(1/2) / (2G)`, which has the same isotropic value. With it the
  shear below lowers the energy to second order (a hand calculation for the sphere average, not
  proved here). The loop term averages `log |p̂ (e₀ + e)|²` over directions at a fixed cutoff on
  `p`, and is not a function of `det e`, so the previous theorem does not apply. For `e₀ ≥ 0` the
  isotropic minimum is the minimum over all `e` with `e₀ + e` invertible.
* `KineticTetradPotential.uniformPotential_minimizer_lt_shear` : at that minimum the shears
  `C diag(x, x⁻¹, 1, 1)`, which keep `det e`, cost energy.
* `KineticTetradPotential.uniformPotential_shear_ge` : the cost is at least
  `C² e₀ (x + x⁻¹)(x + x⁻¹ - 2) / (8 G (e₀ + C))`. For `e₀ > 0` this is quadratic in `x - 1`, a mass
  for this shear mode. At `e₀ = 0` the bound is zero and no mass is claimed.

Uniform fields only. Fluctuations, mixing with kinetic terms, and a regulator that breaks the
coordinate invariance of the action are not treated in the covariant statements.
-/

namespace SKEFTHawking.ADW.UniformTetradCovariance

open Matrix

variable {n : ℕ}

/-- The potential of a uniform tetrad transforms as a density under linear coordinate changes. -/
def CovariantPotential (V : Matrix (Fin n) (Fin n) ℝ → ℝ) : Prop :=
  ∀ e A : Matrix (Fin n) (Fin n) ℝ, A.det ≠ 0 → V (e * A) = |A.det| * V e

namespace CovariantPotential

variable {V : Matrix (Fin n) (Fin n) ℝ → ℝ}

/-- A covariant potential is a cosmological term. -/
theorem eq_abs_det_mul (hV : CovariantPotential V) {e : Matrix (Fin n) (Fin n) ℝ}
    (he : e.det ≠ 0) : V e = |e.det| * V 1 := by
  simpa using hV 1 e he

/-- Rescaling the tetrad multiplies a covariant potential by a power. -/
theorem smul (hV : CovariantPotential V) (e : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : 0 < t) :
    V (t • e) = t ^ n * V e := by
  have h := hV e (t • 1) (by simp [ht.ne'])
  simpa [Matrix.det_smul, abs_of_pos (pow_pos ht n)] using h

/-- A covariant potential that is stationary under rescaling of one invertible tetrad vanishes at
every invertible tetrad. -/
theorem eq_zero_of_stationary (hV : CovariantPotential V) (hn : n ≠ 0)
    {e₀ : Matrix (Fin n) (Fin n) ℝ} (he₀ : e₀.det ≠ 0)
    (hst : HasDerivAt (fun t : ℝ => V (t • e₀)) 0 1) {e : Matrix (Fin n) (Fin n) ℝ}
    (he : e.det ≠ 0) : V e = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ n * V e₀) ((n : ℝ) * 1 ^ (n - 1) * V e₀) 1 :=
    (hasDerivAt_pow n 1).mul_const _
  have h2 : HasDerivAt (fun t : ℝ => V (t • e₀)) ((n : ℝ) * 1 ^ (n - 1) * V e₀) 1 :=
    h1.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds one_pos) fun t ht => hV.smul e₀ ht)
  have h3 : V e₀ = 0 := by
    have h := hst.unique h2
    simpa [hn] using h.symm
  have h4 : V 1 = 0 := by
    have h := hV.eq_abs_det_mul he₀
    rw [h3] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (abs_ne_zero.2 he₀)
  rw [hV.eq_abs_det_mul he, h4, mul_zero]

end CovariantPotential

/-- The volume-preserving shear `diag(x, x⁻¹, 1, 1)`. -/
noncomputable def shear (x : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![x, x⁻¹, 1, 1]

theorem det_shear {x : ℝ} (hx : x ≠ 0) : (shear x).det = 1 := by
  simp [shear, Matrix.det_diagonal, Fin.prod_univ_four, hx]

/-- The cost of a shear of the uniform tetrad `C • 1` in the term `tr(eᵀ e)`. -/
theorem shear_cost (C x : ℝ) :
    ((C • shear x)ᵀ * (C • shear x)).trace - ((C • (1 : Matrix (Fin 4) (Fin 4) ℝ))ᵀ * (C • 1)).trace
      = C ^ 2 * (x ^ 2 + (x⁻¹) ^ 2 - 2) := by
  simp [shear, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Fin.sum_univ_four]
  ring

/-- **A contact term next to a function of the volume.** For `V(e) = c tr(eᵀ e) + F(det e)` with
`c > 0` and any function `F`, a shear that keeps the volume raises the potential of `C • 1`. -/
theorem contact_add_volume_shear_lt {c C x : ℝ} (hc : 0 < c) (hC : C ≠ 0) (hx : 0 < x)
    (hx1 : x ≠ 1) (F : ℝ → ℝ) :
    c * ((C • (1 : Matrix (Fin 4) (Fin 4) ℝ))ᵀ * (C • 1)).trace
        + F (C • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det
      < c * ((C • shear x)ᵀ * (C • shear x)).trace + F (C • shear x).det := by
  have hdet : (C • shear x).det = (C • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det := by
    rw [Matrix.det_smul, Matrix.det_smul, det_shear hx.ne', Matrix.det_one]
  have hpos : 0 < x ^ 2 + (x⁻¹) ^ 2 - 2 := by
    have h : x ^ 2 + (x⁻¹) ^ 2 - 2 = (x - x⁻¹) ^ 2 := by field_simp; ring
    rw [h]
    refine sq_pos_of_ne_zero ?_
    intro h0
    have h1 : x * x = 1 := by
      have : x = x⁻¹ := sub_eq_zero.1 h0
      nth_rewrite 2 [this]; exact mul_inv_cancel₀ hx.ne'
    exact hx1 (by nlinarith)
  have hcost := shear_cost C x
  have hC2 : 0 < C ^ 2 := by positivity
  rw [hdet]
  nlinarith [mul_pos hc (mul_pos hC2 hpos)]

/-! ## The coefficient of the kinetic term, as a density -/

/-- The potential as a function of the densitized inverse tetrad: a linear coordinate change `A`
sends `E` to `|det A| E (A⁻¹)ᵀ` and multiplies the potential by `|det A|`. -/
def DensitizedPotential (V : Matrix (Fin n) (Fin n) ℝ → ℝ) : Prop :=
  ∀ E A : Matrix (Fin n) (Fin n) ℝ, A.det ≠ 0 → V (|A.det| • (E * (A⁻¹)ᵀ)) = |A.det| * V E

/-- In terms of the tetrad itself, a densitized potential is a covariant potential. -/
theorem DensitizedPotential.covariant {V : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hV : DensitizedPotential V) : CovariantPotential fun e => V (|e.det| • (e⁻¹)ᵀ) := by
  intro e A hA
  have h := hV (|e.det| • (e⁻¹)ᵀ) A hA
  refine Eq.trans ?_ h
  show V (|(e * A).det| • ((e * A)⁻¹)ᵀ) = _
  congr 1
  rw [Matrix.det_mul, abs_mul, Matrix.mul_inv_rev, Matrix.transpose_mul, Matrix.smul_mul, smul_smul,
    mul_comm |A.det|]

/-- A densitized potential in dimension `n ≥ 2` that is stationary under rescaling of one invertible
`E₀` vanishes at every invertible `E`. -/
theorem DensitizedPotential.eq_zero_of_stationary {V : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hV : DensitizedPotential V) (hn : 2 ≤ n) {E₀ : Matrix (Fin n) (Fin n) ℝ} (hE₀ : E₀.det ≠ 0)
    (hst : HasDerivAt (fun t : ℝ => V (t • E₀)) 0 1) {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E.det ≠ 0) : V E = 0 := by
  have hscale : ∀ (F : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}, 0 < t →
      V (t ^ (n - 1) • F) = t ^ n * V F := by
    intro F t ht
    have hdet : (t • (1 : Matrix (Fin n) (Fin n) ℝ)).det = t ^ n := by simp
    have h := hV F (t • 1) (by rw [hdet]; exact (pow_pos ht n).ne')
    have hinv : (t • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = t⁻¹ • 1 := by
      rw [Matrix.inv_eq_right_inv]
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    rw [hdet, hinv, abs_of_pos (pow_pos ht n), Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.mul_smul, Matrix.mul_one, smul_smul] at h
    rwa [show t ^ (n - 1) = t ^ n * t⁻¹ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ, mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]]
  have h0 : V E₀ = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ (n - 1)) (((n - 1 : ℕ) : ℝ) * 1 ^ (n - 1 - 1)) 1 :=
      hasDerivAt_pow (n - 1) 1
    have h2 : HasDerivAt (fun t : ℝ => V (t ^ (n - 1) • E₀)) (0 * (((n - 1 : ℕ) : ℝ) * 1 ^ (n - 1 - 1))) 1 :=
      HasDerivAt.comp (h₂ := fun t : ℝ => V (t • E₀)) (1 : ℝ) (by simpa using hst) h1
    have h3 : HasDerivAt (fun t : ℝ => V (t ^ (n - 1) • E₀)) ((n : ℝ) * 1 ^ (n - 1) * V E₀) 1 :=
      ((hasDerivAt_pow n 1).mul_const _).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds one_pos) fun t ht => hscale E₀ ht)
    have h := h2.unique h3
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simpa [hn0, eq_comm] using h
  have hunit : ∀ F : Matrix (Fin n) (Fin n) ℝ, F.det ≠ 0 → IsUnit F.det := fun F h => h.isUnit
  -- `E = |det A| E₀ (A⁻¹)ᵀ` up to a positive factor, with `A = (E₀⁻¹ E)⁻¹ᵀ`
  set A : Matrix (Fin n) (Fin n) ℝ := ((E₀⁻¹ * E)⁻¹)ᵀ with hAdef
  have hB : (E₀⁻¹ * E).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv]
    rw [Ring.inverse_eq_inv']
    exact mul_ne_zero (inv_ne_zero hE₀) hE
  have hA : A.det ≠ 0 := by
    rw [hAdef, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hB
  have hAinv : (A⁻¹)ᵀ = E₀⁻¹ * E := by
    rw [hAdef, ← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      Matrix.nonsing_inv_nonsing_inv _ (hunit _ hB)]
  have h1 := hV E₀ A hA
  rw [hAinv, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hunit _ hE₀), Matrix.one_mul, h0,
    mul_zero] at h1
  -- remove the positive factor `|det A|`
  have hpos : 0 < |A.det| := abs_pos.2 hA
  set t : ℝ := |A.det| ^ (((n - 1 : ℕ) : ℝ)⁻¹) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hpos _
  have htn : t ^ (n - 1) = |A.det| :=
    Real.rpow_inv_natCast_pow hpos.le (by omega)
  have h2 := hscale E ht0
  rw [htn, h1] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (pow_pos ht0 n).ne'

/-! ## Covariance under volume-preserving changes only -/

/-- **A nonzero value at a minimum does not force a tensor mass.** The function
`1 + (|det e| − 1)²` is unchanged by every volume-preserving linear coordinate change, has its global
minimum exactly at `|det e| = 1`, and its value there is `1`. -/
theorem exists_volume_potential_min_ne_zero :
    ∃ V : Matrix (Fin n) (Fin n) ℝ → ℝ, (∀ e A, |A.det| = 1 → V (e * A) = V e) ∧
      (∀ e, V 1 ≤ V e) ∧ (∀ e, V e = V 1 → |e.det| = 1) ∧ V 1 ≠ 0 := by
  refine ⟨fun e => 1 + (|e.det| - 1) ^ 2, fun e A hA => ?_, fun e => ?_, fun e he => ?_, ?_⟩
  · simp only [Matrix.det_mul, abs_mul, hA, mul_one]
  · simp only [Matrix.det_one, abs_one, sub_self]
    nlinarith [sq_nonneg (|e.det| - 1)]
  · simp only [Matrix.det_one, abs_one, sub_self] at he
    have h : (|e.det| - 1) ^ 2 = 0 := by linarith
    linarith [pow_eq_zero_iff two_ne_zero |>.1 h]
  · simp

end SKEFTHawking.ADW.UniformTetradCovariance

/-! ## The potential of a kinetic tetrad for every shape -/

namespace SKEFTHawking.KineticTetradPotential

open Matrix MeasureTheory
open SKEFTHawking.ADW.UniformTetradCovariance (shear det_shear)

/-- An average over directions in four dimensions: unit vectors `p` with `⟨pᵢ pⱼ⟩ = δᵢⱼ / 4`. The
uniform average over the sphere has these properties, and they are all that is used. That fact about
the sphere is standard and is not proved here; `exists_isDirectionAverage` shows only that the
conditions can be met. -/
structure IsDirectionAverage (μ : Measure (Fin 4 → ℝ)) : Prop where
  prob : IsProbabilityMeasure μ
  unit : ∀ᵐ p ∂μ, ∑ i, p i ^ 2 = 1
  second : ∀ i j, ∫ p, p i * p j ∂μ = if i = j then 1 / 4 else 0

/-- The average over the four coordinate axes satisfies `IsDirectionAverage`. -/
theorem exists_isDirectionAverage : ∃ μ : Measure (Fin 4 → ℝ), IsDirectionAverage μ := by
  refine ⟨(4 : ENNReal)⁻¹ • ∑ k : Fin 4, Measure.dirac (Pi.single k 1), ⟨⟨?_⟩, ?_, ?_⟩⟩
  · simp [ENNReal.inv_mul_cancel]
  · refine Measure.ae_smul_measure ?_ _
    rw [← Measure.sum_fintype, Measure.ae_sum_iff]
    intro k
    rw [ae_dirac_iff (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
    simp [Pi.single_apply, ite_pow]
  · intro i j
    rw [integral_smul_measure, integral_finsetSum_measure fun k _ =>
      integrable_dirac eNorm_lt_top]
    simp only [integral_dirac]
    fin_cases i <;> fin_cases j <;> simp [Pi.single_apply]

/-- `|p M|²` for a direction `p` and a coefficient matrix `M`. The row index of `M` is the coordinate
index, the transpose of the convention for the matrices above. -/
def symbolSq (M : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 4 → ℝ) : ℝ := ∑ j, (∑ i, p i * M i j) ^ 2

/-- The potential of a uniform tetrad `e` of any shape next to a fixed kinetic term `e₀`:
`tr(eᵀ e) / (8 G) − (b/2) ⟨log |p̂ (e₀ + e)|²⟩`, for a cutoff on `p` that does not depend on `e`.
The loop term is the one of the fermion determinant when `μ` is the uniform average over the sphere.
The form `tr(eᵀ e) / (8 G)` is an input, the one of the four-fermion model: `KineticTetradPotential`
fixes it only for `e = C • 1`. -/
noncomputable def uniformPotential (μ : Measure (Fin 4 → ℝ)) (G b e₀ : ℝ)
    (e : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (eᵀ * e).trace / (8 * G) - b / 2 * ∫ p, Real.log (symbolSq (e₀ • 1 + e) p) ∂μ

variable {μ : Measure (Fin 4 → ℝ)} {G b e₀ : ℝ}

theorem trace_transpose_mul_self (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (Mᵀ * M).trace = ∑ j, ∑ i, M i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- On a multiple of the identity this is the potential studied above. -/
theorem uniformPotential_smul_one (hμ : IsDirectionAverage μ) (C : ℝ) :
    uniformPotential μ G b e₀ (C • 1) = potential G b e₀ C := by
  have := hμ.prob
  have h : ∫ p, Real.log (symbolSq (e₀ • 1 + C • 1) p) ∂μ = 2 * Real.log (e₀ + C) := by
    rw [integral_congr_ae (g := fun _ => 2 * Real.log (e₀ + C))]
    · simp
    · filter_upwards [hμ.unit] with p hp
      have : symbolSq (e₀ • 1 + C • 1) p = (e₀ + C) ^ 2 := by
        have h2 : ∀ j, ∑ i, p i * (e₀ • (1 : Matrix (Fin 4) (Fin 4) ℝ) + C • 1) i j
            = p j * (e₀ + C) := by
          intro j
          simp [Matrix.one_apply, mul_add, Finset.sum_add_distrib]
        simp only [symbolSq, h2, mul_pow, ← Finset.sum_mul, hp, one_mul]
      rw [this, Real.log_pow]; norm_num
  rw [uniformPotential, h, potential, trace_transpose_mul_self]
  have h4 : ∑ j, ∑ i, (C • (1 : Matrix (Fin 4) (Fin 4) ℝ)) i j ^ 2 = 4 * C ^ 2 := by
    simp [Matrix.one_apply, ite_pow]
  rw [h4]
  ring

theorem integrable_mul_coord (hμ : IsDirectionAverage μ) (i j : Fin 4) :
    Integrable (fun p : Fin 4 → ℝ => p i * p j) μ := by
  have := hμ.prob
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [hμ.unit] with p hp
  have hi : p i ^ 2 ≤ 1 := hp ▸ Finset.single_le_sum (fun k _ => sq_nonneg (p k)) (Finset.mem_univ i)
  have hj : p j ^ 2 ≤ 1 := hp ▸ Finset.single_le_sum (fun k _ => sq_nonneg (p k)) (Finset.mem_univ j)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (p i + p j), sq_nonneg (p i - p j)]

theorem symbolSq_expand (M : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 4 → ℝ) :
    symbolSq M p = ∑ j, ∑ i, ∑ k, M i j * M k j * (p i * p k) := by
  unfold symbolSq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem integrable_symbolSq (hμ : IsDirectionAverage μ) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    Integrable (symbolSq M) μ := by
  rw [funext (symbolSq_expand M)]
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun k _ => (integrable_mul_coord hμ i k).const_mul _

/-- The average of `|p̂ M|²` is `tr(Mᵀ M) / 4`. -/
theorem integral_symbolSq (hμ : IsDirectionAverage μ) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ∫ p, symbolSq M p ∂μ = (Mᵀ * M).trace / 4 := by
  simp_rw [symbolSq_expand]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun k _ => (integrable_mul_coord hμ i k).const_mul _,
    trace_transpose_mul_self, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    (integrable_mul_coord hμ i k).const_mul _, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => (integrable_mul_coord hμ i k).const_mul _]
  simp only [integral_const_mul, hμ.second, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  ring

/-- An invertible coefficient matrix keeps `|p̂ M|²` away from zero. -/
theorem exists_pos_le_symbolSq {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : Fin 4 → ℝ, ∑ i, p i ^ 2 = 1 → c ≤ symbolSq M p := by
  set N : ℝ := ∑ k, ∑ j, M⁻¹ j k ^ 2 with hN
  have key : ∀ p : Fin 4 → ℝ, ∑ i, p i ^ 2 = 1 → 1 ≤ symbolSq M p * N := by
    intro p hp
    have h1 : ∀ k, p k = ∑ j, (∑ i, p i * M i j) * M⁻¹ j k := by
      intro k
      have h := congrFun (Matrix.vecMul_vecMul p M M⁻¹) k
      rw [Matrix.mul_nonsing_inv _ hM.isUnit, Matrix.vecMul_one] at h
      exact h.symm
    calc (1 : ℝ) = ∑ k, p k ^ 2 := hp.symm
      _ ≤ ∑ k, symbolSq M p * ∑ j, M⁻¹ j k ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [h1 k]
          exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = symbolSq M p * N := by rw [← Finset.mul_sum]
  have hN0 : 0 < N := by
    have h := key (Pi.single 0 1) (by simp [Pi.single_apply, ite_pow])
    have hN1 : 0 ≤ N := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    rcases hN1.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h; linarith
    · exact h0
  exact ⟨1 / N, by positivity, fun p hp => by rw [div_le_iff₀ hN0]; exact key p hp⟩

/-- Jensen's inequality for the loop term: `⟨log |p̂ M|²⟩ ≤ log (tr(Mᵀ M) / 4)`. -/
theorem integral_log_symbolSq_le (hμ : IsDirectionAverage μ) {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : M.det ≠ 0) :
    0 < (Mᵀ * M).trace / 4 ∧
      ∫ p, Real.log (symbolSq M p) ∂μ ≤ Real.log ((Mᵀ * M).trace / 4) := by
  have := hμ.prob
  obtain ⟨c, hc, hcle⟩ := exists_pos_le_symbolSq hM
  set a := (Mᵀ * M).trace / 4 with ha
  have ha0 : c ≤ a := by
    rw [ha, ← integral_symbolSq hμ M]
    calc c = ∫ _, c ∂μ := by simp
      _ ≤ _ := integral_mono_ae (integrable_const _) (integrable_symbolSq hμ M)
          (by filter_upwards [hμ.unit] with p hp using hcle p hp)
  have hapos : 0 < a := hc.trans_le ha0
  have hbound : ∀ᵐ p ∂μ, Real.log (symbolSq M p) ≤ symbolSq M p / a - 1 + Real.log a := by
    filter_upwards [hμ.unit] with p hp
    have hx := hc.trans_le (hcle p hp)
    have h := Real.log_le_sub_one_of_pos (div_pos hx hapos)
    rw [Real.log_div hx.ne' hapos.ne'] at h
    linarith
  have hint2 : Integrable (fun p => symbolSq M p / a - 1 + Real.log a) μ :=
    (((integrable_symbolSq hμ M).div_const _).sub (integrable_const _)).add (integrable_const _)
  have hmeas : Measurable (symbolSq M) := by unfold symbolSq; fun_prop
  have hint1 : Integrable (fun p => Real.log (symbolSq M p)) μ := by
    refine Integrable.mono' ((integrable_symbolSq hμ M).add (integrable_const |Real.log c|))
      hmeas.log.aestronglyMeasurable ?_
    filter_upwards [hμ.unit] with p hp
    have hx := hc.trans_le (hcle p hp)
    have h1 := Real.log_le_log hc (hcle p hp)
    have h2 := Real.log_le_sub_one_of_pos hx
    simp only [Real.norm_eq_abs, Pi.add_apply]
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log c)]
  refine ⟨hapos, (integral_mono_ae hint1 hint2 hbound).trans (le_of_eq ?_)⟩
  have hd := (integrable_symbolSq hμ M).div_const a
  have h1 : Integrable (fun p => symbolSq M p / a - 1) μ := hd.sub (integrable_const _)
  rw [integral_add h1 (integrable_const _), integral_sub hd (integrable_const _), integral_div,
    integral_symbolSq hμ M, ← ha, div_self hapos.ne']
  simp

/-- For `e₀ + e` invertible, the potential of any shape is at least that of the isotropic tetrad with
the same `tr(eᵀ e)`. -/
theorem potential_sqrt_le_uniformPotential (hμ : IsDirectionAverage μ) (hb : 0 < b) (he₀ : 0 ≤ e₀)
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : (e₀ • 1 + e).det ≠ 0) :
    0 < e₀ + √((eᵀ * e).trace / 4) ∧
      potential G b e₀ √((eᵀ * e).trace / 4) ≤ uniformPotential μ G b e₀ e := by
  obtain ⟨hpos, hJ⟩ := integral_log_symbolSq_le hμ he
  set T := (eᵀ * e).trace with hT
  have hT0 : 0 ≤ T := by
    rw [hT, trace_transpose_mul_self]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set c := √(T / 4) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = T / 4 := Real.sq_sqrt (by positivity)
  have htr : e.trace ≤ 4 * c := by
    have h1 : e.trace ^ 2 ≤ 4 * T := by
      have hs : ∑ i, e i i ^ 2 ≤ T := by
        rw [hT, trace_transpose_mul_self]
        exact Finset.sum_le_sum fun j _ =>
          Finset.single_le_sum (f := fun i => e i j ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      have h2 : (∑ i, e i i * 1) ^ 2 ≤ (∑ i, e i i ^ 2) * ∑ _i : Fin 4, (1 : ℝ) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h2
      have h3 : e.trace = ∑ i, e i i := rfl
      rw [h3]; push_cast at h2; linarith
    have h2 : e.trace ^ 2 ≤ (4 * c) ^ 2 := by rw [mul_pow, hc2]; linarith
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h2 (by positivity))
  have hM : ((e₀ • 1 + e)ᵀ * (e₀ • 1 + e)).trace / 4 ≤ (e₀ + c) ^ 2 := by
    have hexp : ((e₀ • 1 + e)ᵀ * (e₀ • 1 + e)).trace = 4 * e₀ ^ 2 + 2 * e₀ * e.trace + T := by
      simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_transpose, smul_eq_mul,
        Fintype.card_fin, ← hT]
      push_cast; ring
    rw [hexp]
    nlinarith [mul_le_mul_of_nonneg_left htr he₀]
  have hsum : 0 < e₀ + c := by
    rcases (add_nonneg he₀ hc0).eq_or_lt with h0 | h0
    · rw [← h0, zero_pow two_ne_zero] at hM; linarith
    · exact h0
  refine ⟨hsum, ?_⟩
  have hlog : Real.log (((e₀ • 1 + e)ᵀ * (e₀ • 1 + e)).trace / 4) ≤ 2 * Real.log (e₀ + c) := by
    have h := Real.log_le_log hpos hM
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have h1 := mul_le_mul_of_nonneg_left (hJ.trans hlog) (by positivity : (0 : ℝ) ≤ b / 2)
  have h2 : c ^ 2 / (2 * G) = T / (8 * G) := by rw [hc2]; ring
  unfold potential uniformPotential
  rw [h2, ← hT]
  linarith

/-- **The isotropic minimum is the minimum over all shapes with `e₀ + e` invertible.** Singular
`e₀ + e` is excluded: at `e₀ + e = 0` the physical potential is `+∞`, but `log 0 = 0` in Lean would
give a finite value. At `e₀ = 0` the minimum is not unique, because a rotation of `e` costs
nothing. -/
theorem potential_minimizer_le_uniformPotential (hμ : IsDirectionAverage μ) (hG : 0 < G)
    (hb : 0 < b) (he₀ : 0 ≤ e₀) {e : Matrix (Fin 4) (Fin 4) ℝ} (he : (e₀ • 1 + e).det ≠ 0) :
    uniformPotential μ G b e₀ (minimizer b e₀ G • 1) ≤ uniformPotential μ G b e₀ e := by
  obtain ⟨hpos, h⟩ := potential_sqrt_le_uniformPotential (G := G) hμ hb he₀ he
  rw [uniformPotential_smul_one hμ]
  rcases eq_or_ne √((eᵀ * e).trace / 4) (minimizer b e₀ G) with h0 | h0
  · rwa [h0] at h
  · exact (potential_minimizer_lt_of_pos hG hb hpos h0).le.trans h

/-- The potential is strictly higher at every tetrad with `e₀ + e` invertible whose `tr(eᵀ e)`
differs from the value at the minimum. -/
theorem uniformPotential_minimizer_lt (hμ : IsDirectionAverage μ) (hG : 0 < G) (hb : 0 < b)
    (he₀ : 0 ≤ e₀) {e : Matrix (Fin 4) (Fin 4) ℝ} (he : (e₀ • 1 + e).det ≠ 0)
    (hT : (eᵀ * e).trace ≠ 4 * minimizer b e₀ G ^ 2) :
    uniformPotential μ G b e₀ (minimizer b e₀ G • 1) < uniformPotential μ G b e₀ e := by
  obtain ⟨hpos, h⟩ := potential_sqrt_le_uniformPotential (G := G) hμ hb he₀ he
  rw [uniformPotential_smul_one hμ]
  refine (potential_minimizer_lt_of_pos hG hb hpos fun h0 => hT ?_).trans_le h
  have hT0 : 0 ≤ (eᵀ * e).trace := by
    rw [trace_transpose_mul_self]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← h0, Real.sq_sqrt (by positivity)]
  ring

/-- **At the minimum a volume-preserving shear costs energy.** At the minimum `C`, the shear
`C diag(x, x⁻¹, 1, 1)`, which keeps `det e`, has a higher potential for every `x > 0`, `x ≠ 1`. This
is a strict inequality and says nothing about the second derivative; see
`uniformPotential_shear_ge`. -/
theorem uniformPotential_minimizer_lt_shear (hμ : IsDirectionAverage μ) (hG : 0 < G) (hb : 0 < b)
    (he₀ : 0 ≤ e₀) {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    uniformPotential μ G b e₀ (minimizer b e₀ G • 1)
      < uniformPotential μ G b e₀ (minimizer b e₀ G • shear x) := by
  have hC : 0 < minimizer b e₀ G := minimizer_pos hG hb
  set C := minimizer b e₀ G
  refine uniformPotential_minimizer_lt hμ hG hb he₀ ?_ ?_
  · have h : e₀ • (1 : Matrix (Fin 4) (Fin 4) ℝ) + C • shear x
        = Matrix.diagonal ![e₀ + C * x, e₀ + C * x⁻¹, e₀ + C, e₀ + C] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [shear]
    rw [h, Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val]
    positivity
  · have h : ((C • shear x)ᵀ * (C • shear x)).trace = C ^ 2 * (x ^ 2 + (x⁻¹) ^ 2 + 2) := by
      simp [shear, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
        Fin.sum_univ_four]
      ring
    rw [h]
    have hne : x - x⁻¹ ≠ 0 := by
      intro h0
      have h1 : x * x = 1 := by
        have h2 : x = x⁻¹ := sub_eq_zero.1 h0
        nth_rewrite 2 [h2]; exact mul_inv_cancel₀ hx.ne'
      exact hx1 (by nlinarith)
    have hpos : 0 < (x - x⁻¹) ^ 2 := by positivity
    have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
    have hC2 : 0 < C ^ 2 := by positivity
    nlinarith [mul_pos hC2 hpos]

/-- **The cost of a shear at the minimum, from below.** Since `x + x⁻¹ - 2 = (x - 1)² / x`, the bound
is quadratic in `x - 1` for `e₀ > 0`: this shear mode has a positive mass. For `e₀ = 0` the bound is
zero, and a positive second derivative would need the fourth moments of `μ`, which
`IsDirectionAverage` does not fix. -/
theorem uniformPotential_shear_ge (hμ : IsDirectionAverage μ) (hG : 0 < G) (hb : 0 < b)
    (he₀ : 0 ≤ e₀) {x : ℝ} (hx : 0 < x) :
    minimizer b e₀ G ^ 2 * e₀ * (x + x⁻¹) * (x + x⁻¹ - 2) / (8 * G * (e₀ + minimizer b e₀ G))
      ≤ uniformPotential μ G b e₀ (minimizer b e₀ G • shear x)
        - uniformPotential μ G b e₀ (minimizer b e₀ G • 1) := by
  have hC : 0 < minimizer b e₀ G := minimizer_pos hG hb
  have hm : minimizer b e₀ G * (e₀ + minimizer b e₀ G) = G * b := minimizer_mul hG hb
  rw [uniformPotential_smul_one hμ]
  set C := minimizer b e₀ G
  have hE : 0 < e₀ + C := by linarith
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  have hdiag : e₀ • (1 : Matrix (Fin 4) (Fin 4) ℝ) + C • shear x
      = Matrix.diagonal ![e₀ + C * x, e₀ + C * x⁻¹, e₀ + C, e₀ + C] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shear]
  have hdet : (e₀ • (1 : Matrix (Fin 4) (Fin 4) ℝ) + C • shear x).det ≠ 0 := by
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val]
    positivity
  have htr : ((C • shear x)ᵀ * (C • shear x)).trace = C ^ 2 * (x + x⁻¹) ^ 2 := by
    have h : ((C • shear x)ᵀ * (C • shear x)).trace = C ^ 2 * (x ^ 2 + (x⁻¹) ^ 2 + 2) := by
      simp [shear, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
        Fin.sum_univ_four]
      ring
    rw [h]
    linear_combination (-2 * C ^ 2) * hxx
  obtain ⟨hpos, hJ⟩ := integral_log_symbolSq_le hμ hdet
  have ha : ((e₀ • (1 : Matrix (Fin 4) (Fin 4) ℝ) + C • shear x)ᵀ
      * (e₀ • 1 + C • shear x)).trace / 4
      = (e₀ + C) ^ 2 + (e₀ * C * (x + x⁻¹ - 2) / 2 + C ^ 2 * ((x + x⁻¹) ^ 2 - 4) / 4) := by
    rw [hdiag, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_four]
    simp only [Matrix.cons_val]
    linear_combination (-C ^ 2 / 2) * hxx
  rw [ha] at hpos hJ
  set d := e₀ * C * (x + x⁻¹ - 2) / 2 + C ^ 2 * ((x + x⁻¹) ^ 2 - 4) / 4 with hd
  have hE2 : 0 < (e₀ + C) ^ 2 := by positivity
  have hlog : Real.log ((e₀ + C) ^ 2 + d) ≤ 2 * Real.log (e₀ + C) + d / (e₀ + C) ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hpos hE2)
    rw [Real.log_div hpos.ne' hE2.ne', Real.log_pow, add_div, div_self hE2.ne'] at h
    push_cast at h
    linarith
  have h1 := mul_le_mul_of_nonneg_left (hJ.trans hlog) (by positivity : (0 : ℝ) ≤ b / 2)
  have hbC : b = C * (e₀ + C) / G := by
    rw [eq_div_iff hG.ne']; linarith
  have key : C ^ 2 * e₀ * (x + x⁻¹) * (x + x⁻¹ - 2) / (8 * G * (e₀ + C))
      = C ^ 2 * (x + x⁻¹) ^ 2 / (8 * G) - C ^ 2 / (2 * G) - b / 2 * (d / (e₀ + C) ^ 2) := by
    rw [hbC, hd]
    field_simp
    ring
  rw [key]
  unfold uniformPotential potential
  rw [htr]
  linarith

end SKEFTHawking.KineticTetradPotential
