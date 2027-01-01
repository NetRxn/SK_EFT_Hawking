import SKEFTHawking.MajoranaKramers
import SKEFTHawking.SU2PseudoReality
import SKEFTHawking.ADW.GaussianAuxiliaryComplex

/-!
# Binder cumulants of a system without any phase

A Binder cumulant is used to tell an ordered phase from a disordered one. This module computes the
cumulants for laws that have no order at all, and compares them with the thresholds `0.2` and `0.4`
of the Python function `vestigial_phase_indicator` (in `src/core/formulas.py`).

* `gaussian_scalarBinder`: for the length of a Gaussian vector with `d` independent components, the
  cumulant with the scalar factor 3, `1 - ⟨m⁴⟩ / (3 ⟨m²⟩²)`, is `2 (d - 1) / (3 d)`. This is `5/8`
  for `d = 16` and `16/27` for `d = 9`: the two values differ although nothing is ordered.
* `scalarBinder_tendsto_two_thirds`: for a bounded nonnegative statistic whose mean stays away from
  zero and whose variance tends to zero, the same cumulant tends to `2/3`, the ordered value.
  `occupation_average_scalarBinder_tendsto`: averages of independent occupation numbers do this.
* `scalarBinder_eq_two_thirds_sub`, `scalarBinder_tendsto_two_thirds_iff`: without a bound on the
  statistic, the cumulant is `2/3 - Var(m²) / (3 ⟨m²⟩²)`, so it tends to `2/3` exactly when the
  relative fluctuation of `m²` vanishes.
* `normalizedBinder_gaussian`, `normalizedBinder_ordered`: the vector cumulant divided by its
  ordered value is `0` without order and `1` with full order, for every number of components.
* `gaussian_called_ordered`, `vectorBinder_lt_disordered_threshold`: what the thresholds do to the
  two kinds of cumulant.
* `gaussian_connected_correlator`: `⟨m⁴⟩ - ⟨m²⟩²` is positive without order.

The one-dimensional Gaussian moments are those of `ADW.auxiliaryMoment_even`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal

namespace SKEFTHawking.BinderNullModel

open SU2PseudoReality

noncomputable section

/-! ## Definitions -/

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Binder cumulant with the scalar factor 3, `1 - ⟨m⁴⟩ / (3 ⟨m²⟩²)`, of a statistic `m` under the
law `μ`. -/
def scalarBinder (μ : Measure Ω) (m : Ω → ℝ) : ℝ :=
  binderCumulant (∫ ω, m ω ^ 2 ∂μ) (∫ ω, m ω ^ 4 ∂μ)

/-- Binder cumulant with the factor for `d` components, `1 - d / (d + 2) ⟨m⁴⟩ / ⟨m²⟩²`, of a
statistic `m` under the law `μ`. -/
def vectorBinder (d : ℝ) (μ : Measure Ω) (m : Ω → ℝ) : ℝ :=
  binderCumulantVector (∫ ω, m ω ^ 2 ∂μ) (∫ ω, m ω ^ 4 ∂μ) d

/-- The vector cumulant divided by its value `2 / (d + 2)` at full order. -/
def normalizedBinder (d : ℝ) (μ : Measure Ω) (m : Ω → ℝ) : ℝ :=
  vectorBinder d μ m / (2 / (d + 2))

end Definitions

variable {ι : Type*} [Fintype ι]

/-- Euclidean length of a vector of components. -/
def length (x : ι → ℝ) : ℝ := √(∑ i, x i ^ 2)

/-- Independent centred Gaussian components with common variance `v`. -/
def gaussianVector (ι : Type*) [Fintype ι] (v : ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 v

instance (v : ℝ≥0) : IsProbabilityMeasure (gaussianVector ι v) := by
  unfold gaussianVector
  infer_instance

/-! ## Moments of the length of a Gaussian vector -/

private theorem length_sq (x : ι → ℝ) : length x ^ 2 = ∑ i, x i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i))

private theorem length_fourth (x : ι → ℝ) : length x ^ 4 = (∑ i, x i ^ 2) ^ 2 := by
  rw [← length_sq, ← pow_mul]

private theorem gaussian_moment_two {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 v = v := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have h := ADW.auxiliaryMoment_even (√(v : ℝ)) (Real.sqrt_pos.mpr hv') v
    (Real.sq_sqrt hv'.le).symm 1
  rw [Real.sq_sqrt hv'.le] at h
  norm_num [Nat.factorial] at h
  linarith

private theorem gaussian_moment_four {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ y : ℝ, y ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have h := ADW.auxiliaryMoment_even (√(v : ℝ)) (Real.sqrt_pos.mpr hv') v
    (Real.sq_sqrt hv'.le).symm 2
  rw [Real.sq_sqrt hv'.le] at h
  norm_num [Nat.factorial] at h
  linarith

private theorem memLp_sq (v : ℝ≥0) : MemLp (fun y : ℝ => y ^ 2) 2 (gaussianReal 0 v) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h := ADW.integrable_polynomial_gaussianReal_affine (Polynomial.X ^ 4) (√(v : ℝ)) 0 v
    (Real.sq_sqrt v.coe_nonneg).symm
  simpa [← pow_mul] using h

private theorem memLp_sum_sq (v : ℝ≥0) :
    MemLp (fun x : ι → ℝ => ∑ i, x i ^ 2) 2 (gaussianVector ι v) :=
  memLp_finsetSum _ fun i _ =>
    (memLp_sq v).comp_measurePreserving (measurePreserving_eval (fun _ : ι => gaussianReal 0 v) i)

/-- Second moment of the length: `⟨m²⟩ = d v`. -/
theorem gaussian_length_moment_two {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, length x ^ 2 ∂gaussianVector ι v = Fintype.card ι * v := by
  simp only [length_sq]
  rw [integral_finsetSum]
  · have h (i : ι) : ∫ x : ι → ℝ, x i ^ 2 ∂gaussianVector ι v = v := by
      rw [← gaussian_moment_two hv]
      exact integral_comp_eval (μ := fun _ : ι => gaussianReal 0 v) (f := fun y : ℝ => y ^ 2)
        (by fun_prop)
    simp [h]
  · intro i _
    exact ((memLp_sq v).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι => gaussianReal 0 v) i)).integrable (by norm_num)

/-- Fourth moment of the length: `⟨m⁴⟩ = d (d + 2) v²`. Since `⟨m²⟩ = d v`, the ratio
`⟨m⁴⟩ / ⟨m²⟩²` is `(d + 2) / d`. -/
theorem gaussian_length_moment_four {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, length x ^ 4 ∂gaussianVector ι v =
      Fintype.card ι * (Fintype.card ι + 2) * (v : ℝ) ^ 2 := by
  have hvar : Var[fun y : ℝ => y ^ 2; gaussianReal 0 v] = 2 * (v : ℝ) ^ 2 := by
    rw [variance_eq_sub (memLp_sq v)]
    have h4 : ∫ y : ℝ, ((fun y : ℝ => y ^ 2) ^ 2) y ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
      rw [← gaussian_moment_four hv]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp [← pow_mul])
    rw [h4, gaussian_moment_two hv]
    ring
  have hsum := variance_sum_pi (μ := fun _ : ι => gaussianReal 0 v)
    (X := fun _ y => y ^ 2) fun _ => memLp_sq v
  rw [show (∑ i : ι, fun x : ι → ℝ => x i ^ 2) = fun x => ∑ i, x i ^ 2 by
    ext x; simp, hvar] at hsum
  have hsub := variance_eq_sub (memLp_sum_sq (ι := ι) v)
  have hm : ∫ x : ι → ℝ, ∑ i, x i ^ 2 ∂gaussianVector ι v = Fintype.card ι * v := by
    simpa only [length_sq] using gaussian_length_moment_two (ι := ι) hv
  have hsum' : Var[fun x : ι → ℝ => ∑ i, x i ^ 2; gaussianVector ι v]
      = Fintype.card ι * (2 * (v : ℝ) ^ 2) := by
    rw [gaussianVector, hsum]
    simp
  rw [hm, hsum'] at hsub
  have hgoal : ∫ x, length x ^ 4 ∂gaussianVector ι v
      = ∫ x, ((fun x : ι → ℝ => ∑ i, x i ^ 2) ^ 2) x ∂gaussianVector ι v :=
    integral_congr_ae (Eventually.of_forall fun x => length_fourth x)
  rw [hgoal]
  linear_combination -hsub

private theorem card_mul_pos [Nonempty ι] {v : ℝ≥0} (hv : v ≠ 0) :
    (0 : ℝ) < Fintype.card ι * v := by
  have h1 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h2 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  positivity

private theorem gaussian_moment_ratio [Nonempty ι] {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, length x ^ 4 ∂gaussianVector ι v =
      (1 + 2 / (Fintype.card ι : ℝ)) * (∫ x, length x ^ 2 ∂gaussianVector ι v) ^ 2 := by
  have h1 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [gaussian_length_moment_four hv, gaussian_length_moment_two hv]
  field_simp

/-! ## The scalar cumulant without order -/

/-- **The scalar Binder cumulant of a disordered vector is not zero.** For the length of a vector of
`d` independent Gaussian components it is `2 (d - 1) / (3 d)`, for every variance. It is zero only
for `d = 1`, the case for which the factor 3 is made. -/
theorem gaussian_scalarBinder [Nonempty ι] {v : ℝ≥0} (hv : v ≠ 0) :
    scalarBinder (gaussianVector ι v) length =
      2 * ((Fintype.card ι : ℝ) - 1) / (3 * Fintype.card ι) := by
  have h1 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h2 : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [scalarBinder, binderCumulant, gaussian_length_moment_four hv, gaussian_length_moment_two hv]
  field_simp
  ring

/-- **The offset between sixteen and nine components without any order.** Sixteen independent
Gaussian tetrad components give `5/8`, and nine independent Gaussian components, as many as a
traceless symmetric `4 × 4` tensor has, give `16/27`. The difference `7/216` comes from the number
of components. The traceless part of `EᵀE` is quadratic in `E` and is not of this form on a finite
lattice; these values are for the Gaussian model. A metric that keeps its trace has a nonzero mean
without order. If its relative fluctuations vanish with the volume, its scalar cumulant tends to
`2/3` (`scalarBinder_tendsto_two_thirds_iff`), which is above the tetrad value `5/8`. -/
theorem gaussian_scalarBinder_tetrad_metric {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0) :
    scalarBinder (gaussianVector (Fin 4 × Fin 4) v) length = 5 / 8 ∧
      scalarBinder (gaussianVector (Fin 9) w) length = 16 / 27 := by
  rw [gaussian_scalarBinder hv, gaussian_scalarBinder hw]
  norm_num

/-! ## Normalized cumulants -/

section Normalized

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The normalized cumulant is zero without order**, for every number of components. It uses
`binder_vector_gaussian`, whose hypothesis on the fourth moment is proved here. -/
theorem normalizedBinder_gaussian [Nonempty ι] {v : ℝ≥0} (hv : v ≠ 0) :
    normalizedBinder (Fintype.card ι) (gaussianVector ι v) length = 0 := by
  have h1 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h2 : (Fintype.card ι : ℝ) + 2 ≠ 0 := by positivity
  have h3 : ∫ x, length x ^ 2 ∂gaussianVector ι v ≠ 0 := by
    rw [gaussian_length_moment_two hv]
    exact (card_mul_pos hv).ne'
  rw [normalizedBinder, vectorBinder, gaussian_moment_ratio hv, binder_vector_gaussian _ _ h3 h1 h2,
    zero_div]

/-- The vector cumulant of a statistic with one nonzero value is `2 / (d + 2)`, by
`binder_vector_ordered`. -/
theorem vectorBinder_ordered {m : Ω → ℝ} {c d : ℝ} (hc : c ≠ 0) (hd : 0 < d)
    (hm : ∀ᵐ ω ∂μ, m ω = c) : vectorBinder d μ m = 2 / (d + 2) := by
  have h (k : ℕ) : ∫ ω, m ω ^ k ∂μ = c ^ k := by
    rw [integral_congr_ae (hm.mono fun ω h => by simp only [h] : _ =ᵐ[μ] fun _ => c ^ k)]
    simp
  rw [vectorBinder, h, h, show c ^ 4 = (c ^ 2) ^ 2 by ring]
  exact binder_vector_ordered _ _ (pow_ne_zero 2 hc) (by positivity)

/-- **The normalized cumulant is one at full order**, where the statistic has one nonzero value, for
every number `d > 0` of components. -/
theorem normalizedBinder_ordered {m : Ω → ℝ} {c d : ℝ} (hc : c ≠ 0) (hd : 0 < d)
    (hm : ∀ᵐ ω ∂μ, m ω = c) : normalizedBinder d μ m = 1 := by
  rw [normalizedBinder, vectorBinder_ordered hc hd hm]
  exact div_self (by positivity)

/-! ## The thresholds of the classifier -/

private theorem sq_moment_two_le {m : Ω → ℝ} (hm : MemLp (fun ω => m ω ^ 2) 2 μ) :
    (∫ ω, m ω ^ 2 ∂μ) ^ 2 ≤ ∫ ω, m ω ^ 4 ∂μ := by
  have h := variance_eq_sub hm
  have h4 : ∫ ω, ((fun ω => m ω ^ 2) ^ 2) ω ∂μ = ∫ ω, m ω ^ 4 ∂μ :=
    integral_congr_ae (Eventually.of_forall fun ω => by simp [← pow_mul])
  rw [h4] at h
  linarith [variance_nonneg (fun ω => m ω ^ 2) μ]

/-- The vector cumulant of any statistic is at most its ordered value `2 / (d + 2)`. -/
theorem vectorBinder_le {m : Ω → ℝ} {d : ℝ} (hd : 0 < d)
    (hm : MemLp (fun ω => m ω ^ 2) 2 μ) (h0 : ∫ ω, m ω ^ 2 ∂μ ≠ 0) :
    vectorBinder d μ m ≤ 2 / (d + 2) := by
  rw [← binder_vector_ordered _ d h0 (by positivity)]
  unfold vectorBinder binderCumulantVector
  have h := sq_moment_two_le hm
  gcongr

/-- **With the vector cumulants, every state is called disordered.** For more than eight components
the vector cumulant of any statistic with finite fourth moment and nonzero second moment, ordered
or not, is below `1/5`. The function `vestigial_phase_indicator` in `src/core/formulas.py` calls a
cumulant below `0.2` disordered and one above `0.4` ordered, so with the factors for `d = 16` and
`d = 9` components it answers `pre_geometric` for every such statistic. -/
theorem vectorBinder_lt_disordered_threshold {m : Ω → ℝ} {d : ℝ} (hd : 8 < d)
    (hm : MemLp (fun ω => m ω ^ 2) 2 μ) (h0 : ∫ ω, m ω ^ 2 ∂μ ≠ 0) :
    vectorBinder d μ m < 1 / 5 := by
  refine (vectorBinder_le (by linarith) hm h0).trans_lt ?_
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

end Normalized

/-- **With the scalar cumulant, a disordered vector is called ordered.** For three or more
independent Gaussian components the scalar cumulant of the length is above `2/5`, the value above
which `vestigial_phase_indicator` in `src/core/formulas.py` calls a cumulant ordered. For sixteen
and nine independent Gaussian components that function answers `tetrad_ordered`. -/
theorem gaussian_called_ordered (hd : 3 ≤ Fintype.card ι) {v : ℝ≥0} (hv : v ≠ 0) :
    2 / 5 < scalarBinder (gaussianVector ι v) length := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have h : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
  rw [gaussian_scalarBinder hv, div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- The four values for sixteen independent Gaussian components, as for a tetrad, and for nine
independent Gaussian components, compared with the thresholds `1/5` and `2/5` of
`vestigial_phase_indicator` in `src/core/formulas.py`: both disordered scalar values are above
`2/5`, both fully ordered vector values are below `1/5`. Here `m₂` is any nonzero second moment. The
traceless part of `EᵀE` is quadratic in `E` and is not of this form on a finite lattice; these
values are for the Gaussian model. -/
theorem classifier_values {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0) {m₂ : ℝ} (hm : m₂ ≠ 0) :
    2 / 5 < scalarBinder (gaussianVector (Fin 4 × Fin 4) v) length ∧
      2 / 5 < scalarBinder (gaussianVector (Fin 9) w) length ∧
      binderCumulantVector m₂ (m₂ ^ 2) 16 < 1 / 5 ∧ binderCumulantVector m₂ (m₂ ^ 2) 9 < 1 / 5 := by
  refine ⟨gaussian_called_ordered (by simp) hv, gaussian_called_ordered (by simp) hw, ?_, ?_⟩ <;>
    rw [binder_vector_ordered _ _ hm (by norm_num)] <;> norm_num

/-! ## The connected correlator -/

/-- **The connected correlator is positive without order**: for the length of a Gaussian vector,
`⟨m⁴⟩ - ⟨m²⟩² = (2 / d) ⟨m²⟩²`, and this is positive. So a positive value of this quantity, which
the Python function `metric_correlator_connected` in `src/core/formulas.py` returns, is no sign of
a vestigial phase. -/
theorem gaussian_connected_correlator [Nonempty ι] {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, length x ^ 4 ∂gaussianVector ι v - (∫ x, length x ^ 2 ∂gaussianVector ι v) ^ 2
        = 2 / Fintype.card ι * (∫ x, length x ^ 2 ∂gaussianVector ι v) ^ 2 ∧
      0 < ∫ x, length x ^ 4 ∂gaussianVector ι v -
        (∫ x, length x ^ 2 ∂gaussianVector ι v) ^ 2 := by
  have h : ∫ x, length x ^ 4 ∂gaussianVector ι v - (∫ x, length x ^ 2 ∂gaussianVector ι v) ^ 2
      = 2 / Fintype.card ι * (∫ x, length x ^ 2 ∂gaussianVector ι v) ^ 2 := by
    rw [gaussian_moment_ratio hv]
    ring
  refine ⟨h, ?_⟩
  rw [h, gaussian_length_moment_two hv]
  have h1 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h2 := card_mul_pos (ι := ι) hv
  positivity

/-! ## Averages of nonnegative numbers -/

section Averages

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The scalar cumulant measures the relative fluctuation of `m²`**:
`U = 2/3 - Var(m²) / (3 ⟨m²⟩²)`, for every statistic with finite fourth moment and nonzero second
moment. No bound on the statistic is assumed. -/
theorem scalarBinder_eq_two_thirds_sub {m : Ω → ℝ} (hm : MemLp (fun ω => m ω ^ 2) 2 μ)
    (h0 : ∫ ω, m ω ^ 2 ∂μ ≠ 0) :
    scalarBinder μ m = 2 / 3 - Var[fun ω => m ω ^ 2; μ] / (3 * (∫ ω, m ω ^ 2 ∂μ) ^ 2) := by
  have h4 : ∫ ω, ((fun ω => m ω ^ 2) ^ 2) ω ∂μ = ∫ ω, m ω ^ 4 ∂μ :=
    integral_congr_ae (Eventually.of_forall fun ω => by simp [← pow_mul])
  rw [variance_eq_sub hm, h4, scalarBinder, binderCumulant]
  field_simp
  ring

/-- **When the scalar cumulant tends to the ordered value.** Along any family of systems and for any
statistic with finite fourth moment and nonzero second moment, the scalar cumulant tends to `2/3`
exactly when `Var(m²) / ⟨m²⟩²` tends to zero. This fits a statistic without a bound, such as a
metric that keeps its trace: its mean is nonzero without order, so its relative fluctuations can
vanish without order, and the limit `2/3` is no evidence of order for it. The averages of
`occupation_average_scalarBinder_tendsto` are a case without order. -/
theorem scalarBinder_tendsto_two_thirds_iff {α : Type*} {l : Filter α} {X : α → Type*}
    [∀ a, MeasurableSpace (X a)] {P : ∀ a, Measure (X a)} [∀ a, IsProbabilityMeasure (P a)]
    {m : ∀ a, X a → ℝ} (hm : ∀ a, MemLp (fun x => m a x ^ 2) 2 (P a))
    (h0 : ∀ a, ∫ x, m a x ^ 2 ∂P a ≠ 0) :
    Tendsto (fun a => scalarBinder (P a) (m a)) l (𝓝 (2 / 3)) ↔
      Tendsto (fun a => Var[fun x => m a x ^ 2; P a] / (∫ x, m a x ^ 2 ∂P a) ^ 2) l (𝓝 0) := by
  have h (a : α) : scalarBinder (P a) (m a) =
      2 / 3 - Var[fun x => m a x ^ 2; P a] / (∫ x, m a x ^ 2 ∂P a) ^ 2 / 3 := by
    rw [scalarBinder_eq_two_thirds_sub (hm a) (h0 a), div_div, mul_comm (3 : ℝ)]
  constructor
  · intro ht
    have h1 := (ht.const_sub (2 / 3)).mul_const 3
    rw [sub_self, zero_mul] at h1
    refine h1.congr fun a => ?_
    rw [h a]
    ring
  · intro ht
    have h1 := (ht.div_const 3).const_sub (2 / 3)
    rw [zero_div, sub_zero] at h1
    exact h1.congr fun a => (h a).symm

/-- **Explicit bound for a statistic with small variance.** If `0 ≤ m ≤ B` and the mean of `m` is
positive, the scalar cumulant lies within `4 B² Var(m) / (3 ⟨m⟩⁴)` below `2/3`. -/
theorem scalarBinder_near_two_thirds {m : Ω → ℝ} {B : ℝ} (hm : AEMeasurable m μ)
    (hb : ∀ᵐ ω ∂μ, m ω ∈ Set.Icc 0 B) (hpos : 0 < ∫ ω, m ω ∂μ) :
    2 / 3 - 4 * B ^ 2 * Var[m; μ] / (3 * (∫ ω, m ω ∂μ) ^ 4) ≤ scalarBinder μ m ∧
      scalarBinder μ m ≤ 2 / 3 := by
  set e := ∫ ω, m ω ∂μ with he
  have hmL : MemLp m 2 μ := memLp_of_bounded hb hm.aestronglyMeasurable 2
  have hb2 : ∀ᵐ ω ∂μ, m ω ^ 2 ∈ Set.Icc 0 (B ^ 2) :=
    hb.mono fun ω h => ⟨sq_nonneg _, pow_le_pow_left₀ h.1 h.2 2⟩
  have hm2L : MemLp (fun ω => m ω ^ 2) 2 μ :=
    memLp_of_bounded hb2 (hm.pow_const 2).aestronglyMeasurable 2
  have heB : e ≤ B := by
    have h := integral_mono_ae (hmL.integrable (by norm_num)) (integrable_const B)
      (hb.mono fun ω h => h.2)
    simpa using h
  have hV : Var[m; μ] = ∫ ω, m ω ^ 2 ∂μ - e ^ 2 := variance_eq_sub hmL
  have hW : Var[fun ω => m ω ^ 2; μ] = ∫ ω, m ω ^ 4 ∂μ - (∫ ω, m ω ^ 2 ∂μ) ^ 2 := by
    rw [variance_eq_sub hm2L]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp [← pow_mul])
  have hWV : Var[fun ω => m ω ^ 2; μ] ≤ 4 * B ^ 2 * Var[m; μ] := by
    have h1 : Var[fun ω => m ω ^ 2; μ] ≤ ∫ ω, (m ω ^ 2 - e ^ 2) ^ 2 ∂μ := by
      rw [← variance_sub_const hm2L.aestronglyMeasurable (e ^ 2)]
      exact variance_le_expectation_sq (hm2L.aestronglyMeasurable.sub aestronglyMeasurable_const)
    refine h1.trans ?_
    rw [variance_eq_integral hm, ← integral_const_mul]
    refine integral_mono_ae ((hm2L.sub (memLp_const (e ^ 2))).integrable_sq)
      ((hmL.sub (memLp_const e)).integrable_sq.const_mul _) ?_
    filter_upwards [hb] with ω hω
    have h2 : (m ω + e) ^ 2 ≤ 4 * B ^ 2 := by
      nlinarith [hω.1, hω.2, hpos]
    calc (m ω ^ 2 - e ^ 2) ^ 2 = (m ω + e) ^ 2 * (m ω - e) ^ 2 := by ring
      _ ≤ 4 * B ^ 2 * (m ω - e) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hV0 := variance_nonneg m μ
  have hW0 := variance_nonneg (fun ω => m ω ^ 2) μ
  rw [scalarBinder, binderCumulant]
  set A := ∫ ω, m ω ^ 2 ∂μ
  set F := ∫ ω, m ω ^ 4 ∂μ
  have hA : e ^ 2 ≤ A := by linarith
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hid : 1 - F / (3 * A ^ 2) = 2 / 3 - (F - A ^ 2) / (3 * A ^ 2) := by
    field_simp
    ring
  rw [hid, ← hW]
  constructor
  · have h4 : e ^ 4 ≤ A ^ 2 := by
      calc e ^ 4 = (e ^ 2) ^ 2 := by ring
        _ ≤ A ^ 2 := pow_le_pow_left₀ (sq_nonneg e) hA 2
    have : Var[fun ω => m ω ^ 2; μ] / (3 * A ^ 2) ≤ 4 * B ^ 2 * Var[m; μ] / (3 * e ^ 4) := by
      gcongr
    linarith
  · have : 0 ≤ Var[fun ω => m ω ^ 2; μ] / (3 * A ^ 2) := by positivity
    linarith

/-- **A bounded nonnegative statistic with small fluctuations looks ordered.** Along any family of
systems, if `0 ≤ m ≤ B`, the mean of `m` stays above some `c > 0` and its variance tends to zero,
then the scalar cumulant tends to `2/3`, the value for full order, whatever the systems are. So the
value `2/3` is no evidence of order for such a statistic. If the mean stays above `c` at every
coupling, as for an average of occupation numbers, the limit is the same at every coupling where
the variance vanishes, and the cumulant does not separate phases there. The bound `B` cannot be
dropped, see `unbounded_statistic`. For a statistic without a bound, see
`scalarBinder_tendsto_two_thirds_iff`. -/
theorem scalarBinder_tendsto_two_thirds {α : Type*} {l : Filter α} {X : α → Type*}
    [∀ a, MeasurableSpace (X a)] {P : ∀ a, Measure (X a)} [∀ a, IsProbabilityMeasure (P a)]
    {m : ∀ a, X a → ℝ} {B c : ℝ} (hc : 0 < c) (hm : ∀ a, AEMeasurable (m a) (P a))
    (hb : ∀ a, ∀ᵐ x ∂P a, m a x ∈ Set.Icc 0 B) (hmean : ∀ a, c ≤ ∫ x, m a x ∂P a)
    (hvar : Tendsto (fun a => Var[m a; P a]) l (𝓝 0)) :
    Tendsto (fun a => scalarBinder (P a) (m a)) l (𝓝 (2 / 3)) := by
  have hlow : Tendsto (fun a => 2 / 3 - 4 * B ^ 2 * Var[m a; P a] / (3 * c ^ 4)) l
      (𝓝 (2 / 3)) := by
    have h := ((hvar.const_mul (4 * B ^ 2)).div_const (3 * c ^ 4)).const_sub (2 / 3)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun a => ?_)
    fun a => (scalarBinder_near_two_thirds (hm a) (hb a) (hc.trans_le (hmean a))).2
  refine le_trans ?_
    (scalarBinder_near_two_thirds (hm a) (hb a) (hc.trans_le (hmean a))).1
  have h0 := variance_nonneg (m a) (P a)
  have h1 := hmean a
  dsimp only
  gcongr

/-- **Occupation averages of independent sites.** On `N + 1` independent sites with the same law `ν`
of an occupation number between 0 and 1 and a positive mean, no transition is possible. The scalar
cumulant of the average occupation nevertheless tends to the ordered value `2/3`. -/
theorem occupation_average_scalarBinder_tendsto {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) 1) (hpos : 0 < ∫ y, y ∂ν) :
    Tendsto (fun N : ℕ => scalarBinder (Measure.pi fun _ : Fin (N + 1) => ν)
      fun x => ((N : ℝ) + 1)⁻¹ * ∑ i, x i) atTop (𝓝 (2 / 3)) := by
  have hL : MemLp (fun y : ℝ => y) 2 ν := memLp_of_bounded hν aestronglyMeasurable_id 2
  have hsite (N : ℕ) : ∀ᵐ x ∂(Measure.pi fun _ : Fin (N + 1) => ν),
      ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    exact fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin (N + 1) => ν) i).ae hν
  have hmean (N : ℕ) : ∫ x, ((N : ℝ) + 1)⁻¹ * ∑ i, x i ∂(Measure.pi fun _ : Fin (N + 1) => ν)
      = ∫ y, y ∂ν := by
    have hN : (N : ℝ) + 1 ≠ 0 := by positivity
    rw [integral_const_mul, integral_finsetSum]
    · have h (i : Fin (N + 1)) : ∫ x : Fin (N + 1) → ℝ, x i ∂(Measure.pi fun _ => ν)
          = ∫ y, y ∂ν :=
        integral_comp_eval (μ := fun _ : Fin (N + 1) => ν) (f := fun y : ℝ => y)
          aestronglyMeasurable_id
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    · intro i _
      exact (hL.comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin (N + 1) => ν) i)).integrable (by norm_num)
  have hvar (N : ℕ) : Var[fun x => ((N : ℝ) + 1)⁻¹ * ∑ i, x i;
      Measure.pi fun _ : Fin (N + 1) => ν] = Var[fun y : ℝ => y; ν] * (1 / ((N : ℝ) + 1)) := by
    have h := variance_sum_pi (μ := fun _ : Fin (N + 1) => ν) (X := fun _ y => y) fun _ => hL
    rw [show (∑ i : Fin (N + 1), fun x : Fin (N + 1) → ℝ => x i) = fun x => ∑ i, x i by
      ext x; simp] at h
    rw [variance_const_mul, h]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have hN : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  refine scalarBinder_tendsto_two_thirds (B := 1) hpos (fun N => by fun_prop) (fun N => ?_)
    (fun N => (hmean N).ge) ?_
  · filter_upwards [hsite N] with x hx
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hx i).1), ?_⟩
    rw [inv_mul_le_iff₀ hN, mul_one]
    exact (Finset.sum_le_sum fun i _ => (hx i).2).trans (by simp)
  · simp only [hvar]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (Var[fun y : ℝ => y; ν])

/-- **Small variance alone is not enough.** For every `N ≥ 1` there is a nonnegative statistic with
mean at least 1 and variance at most `1 / N` whose scalar cumulant is at most `1 - N / 12`: a rare
large value does not matter for the variance but dominates the fourth moment. So the upper bound in
`scalarBinder_tendsto_two_thirds` is needed. -/
theorem unbounded_statistic (N : ℕ) (hN : 1 ≤ N) :
    ∃ (P : Measure Bool) (m : Bool → ℝ), IsProbabilityMeasure P ∧ (∀ b, 0 ≤ m b) ∧
      1 ≤ ∫ b, m b ∂P ∧ Var[m; P] ≤ 1 / N ∧ scalarBinder P m ≤ 1 - N / 12 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hp : 1 / (N : ℝ) ^ 3 ∈ unitInterval :=
    ⟨by positivity, by rw [div_le_one (by positivity)]; exact one_le_pow₀ hN1⟩
  set p : unitInterval := ⟨1 / (N : ℝ) ^ 3, hp⟩ with hpdef
  have hpv : (p : ℝ) = 1 / (N : ℝ) ^ 3 := rfl
  let m : Bool → ℝ := fun b => if b then N else 1
  have hint (f : Bool → ℝ) : ∫ b, f b ∂(bernoulliMeasure true false p)
      = (p : ℝ) * f true + (1 - p) * f false := by
    rw [integral_bernoulliMeasure]
    simp
  have h1 : ∫ b, m b ∂(bernoulliMeasure true false p) = p * N + (1 - p) := by
    rw [hint]; simp [m]
  have h2 : ∫ b, m b ^ 2 ∂(bernoulliMeasure true false p) = p * N ^ 2 + (1 - p) := by
    rw [hint]; simp [m]
  have h4 : ∫ b, m b ^ 4 ∂(bernoulliMeasure true false p) = p * N ^ 4 + (1 - p) := by
    rw [hint]; simp [m]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hpN2 : (p : ℝ) * N ^ 2 = 1 / N := by rw [hpv]; field_simp
  have hpN4 : (p : ℝ) * N ^ 4 = N := by rw [hpv]; field_simp
  have hle : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one hN0]; exact hN1
  have hmean : 1 ≤ ∫ b, m b ∂(bernoulliMeasure true false p) := by
    rw [h1]; nlinarith
  refine ⟨bernoulliMeasure true false p, m, inferInstance, ?_, hmean, ?_, ?_⟩
  · intro b
    cases b <;> simp [m]
  · have hL : MemLp m 2 (bernoulliMeasure true false p) :=
      MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) (N : ℝ)
        (Eventually.of_forall fun b => by cases b <;> simp [m, hN1])
    have hv := variance_eq_sub hL
    have h2' : ∫ b, (m ^ 2) b ∂(bernoulliMeasure true false p) = p * N ^ 2 + (1 - p) := h2
    rw [h2'] at hv
    rw [hv]
    nlinarith
  · rw [scalarBinder, binderCumulant, h2, h4, hpN2, hpN4]
    have ha : 0 < 1 / (N : ℝ) + (1 - p) := by
      have : 0 < 1 / (N : ℝ) := by positivity
      linarith
    have hb : (1 / (N : ℝ) + (1 - p)) ^ 2 ≤ 4 := by nlinarith
    have : (N : ℝ) / 12 ≤ (N + (1 - p)) / (3 * (1 / (N : ℝ) + (1 - p)) ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith

end Averages

end

end SKEFTHawking.BinderNullModel
