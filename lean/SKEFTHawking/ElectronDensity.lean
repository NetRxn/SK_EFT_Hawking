import SKEFTHawking.MolecularHamiltonian
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The one-particle density of an N-electron state

For a state `Ψ` with one `L²(ℝ^{3N})` component for each spin label, the density is
`n(r) = Σ_s Σ_i ∫ |Ψ_s|² δ(x_i - r) dx`. It is built as a measure: `|Ψ_s|² dx` is pushed forward
along the position of electron `i` and summed over electrons and labels (`densityMeasure`). That
measure is absolutely continuous, and `electronDensity` is its Radon-Nikodym derivative.

## Derived here

* `electronDensity_nonneg`, `integrable_electronDensity`, `integral_electronDensity`: the density is
  nonnegative and integrates to `N ‖Ψ‖²`.
* `integral_mul_electronDensity`: `∫ n v = Σ_s Σ_i ∫ |Ψ_s(x)|² v(x_i) dx` for every measurable `v`
  for which the terms on the right are integrable. `integrable_mul_electronDensity`: `n v` is then
  integrable, so the left side is not a default value.
* `electronDensity_eq_of_ae_eq`: two functions of the form `electronDensity Ψ` that agree almost
  everywhere are equal. This says nothing about other functions: one that equals a density almost
  everywhere need not be `electronDensity` of any state.

## Scope

The label type is any finite type, and no antisymmetry is assumed. The sum runs over spin labels, so
this is the total density, not a spin density. Which functions arise as densities is not addressed.

lean_dft (hyllios, Apache-2.0) has a one-particle density for spinless antisymmetric states
(`DFT/Continuum/Coulomb/GroundDensity.lean`). This file is not a port of it.
-/

namespace SKEFTHawking.DFT
open MeasureTheory QuantumMechanics
open scoped ENNReal

section Position
variable {N : ℕ}

/-- `electronPos · i` as a linear map. -/
noncomputable def electronPosLinear (i : Fin N) : Space (3 * N) →ₗ[ℝ] Space 3 where
  toFun x := electronPos x i
  map_add' x y := by ext j; simp [electronPos]
  map_smul' c x := by ext j; simp [electronPos]

lemma electronPosLinear_surjective (i : Fin N) :
    Function.Surjective (electronPosLinear (N := N) i) := by
  intro y
  refine ⟨⟨fun k => if h : (k : ℕ) / 3 = i then y.val ⟨(k : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩ else 0⟩, ?_⟩
  ext j
  have h1 : (3 * (i : ℕ) + (j : ℕ)) / 3 = i := by have := j.2; omega
  have h2 : (3 * (i : ℕ) + (j : ℕ)) % 3 = j := by have := j.2; omega
  have h3 : (⟨(3 * (i : ℕ) + (j : ℕ)) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = j := Fin.ext h2
  change (if h : (3 * (i : ℕ) + (j : ℕ)) / 3 = i then
    y.val ⟨(3 * (i : ℕ) + (j : ℕ)) % 3, Nat.mod_lt _ (by norm_num)⟩ else 0) = y.val j
  rw [dite_eq_left h1, h3]

/-- Null sets of `ℝ³` pull back to null sets of the configuration space. -/
lemma map_electronPos_absolutelyContinuous (i : Fin N) :
    (volume : Measure (Space (3 * N))).map (fun x => electronPos x i) ≪ volume := by
  obtain ⟨c, -, hc⟩ := LinearMap.exists_map_addHaar_eq_smul_addHaar (electronPosLinear (N := N) i)
    (volume : Measure (Space (3 * N))) (volume : Measure (Space 3)) (electronPosLinear_surjective i)
  change (volume : Measure (Space (3 * N))).map (electronPosLinear (N := N) i) ≪ volume
  rw [hc]
  exact Measure.smul_absolutelyContinuous

end Position

section Density
variable {N : ℕ} {S : Type*} [Fintype S]

/-- States: one `L²(ℝ^{3N})` component for each spin label. -/
local notation "States" => PiLp 2 (fun _ : S => SpaceDHilbertSpace (3 * N))

/-- The position distribution of electron `i` in the component with label `s`. -/
noncomputable def electronMeasure (Ψ : States) (s : S) (i : Fin N) : Measure (Space 3) :=
  (volume.withDensity fun x => ‖Ψ s x‖ₑ ^ 2).map fun x => electronPos x i

/-- The expected number of electrons in a region. -/
noncomputable def densityMeasure (Ψ : States) : Measure (Space 3) :=
  ∑ s, ∑ i, electronMeasure Ψ s i

/-- The one-particle density: the Lebesgue density of `densityMeasure`. -/
noncomputable def electronDensity (Ψ : States) (r : Space 3) : ℝ :=
  ((densityMeasure Ψ).rnDeriv volume r).toReal

lemma measurable_electronPos (i : Fin N) : Measurable fun x : Space (3 * N) => electronPos x i :=
  (electronPos_continuous i).measurable

omit [Fintype S] in
lemma aemeasurable_enorm_sq (Ψ : States) (s : S) :
    AEMeasurable (fun x => ‖Ψ s x‖ₑ ^ 2) (volume : Measure (Space (3 * N))) :=
  (Lp.aestronglyMeasurable (Ψ s)).eNorm.pow_const 2

omit [Fintype S] in
lemma electronMeasure_absolutelyContinuous (Ψ : States) (s : S) (i : Fin N) :
    electronMeasure Ψ s i ≪ volume :=
  ((withDensity_absolutelyContinuous _ _).map (measurable_electronPos i)).trans
    (map_electronPos_absolutelyContinuous i)

omit [Fintype S] in
lemma lintegral_enorm_sq (Ψ : States) (s : S) :
    ∫⁻ x, ‖Ψ s x‖ₑ ^ 2 = ENNReal.ofReal (‖Ψ s‖ ^ 2) := by
  have h := Lp.eNorm_def (Ψ s)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable _)] at h
  have h2 : ‖Ψ s‖ₑ ^ 2 = ∫⁻ x, ‖Ψ s x‖ₑ ^ 2 := by
    rw [h, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [← h2, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

omit [Fintype S] in
lemma electronMeasure_univ (Ψ : States) (s : S) (i : Fin N) :
    electronMeasure Ψ s i Set.univ = ENNReal.ofReal (‖Ψ s‖ ^ 2) := by
  rw [electronMeasure, Measure.map_apply (measurable_electronPos i) MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_enorm_sq]

/-- The total number of electrons, times `‖Ψ‖²`. -/
lemma densityMeasure_univ (Ψ : States) :
    densityMeasure Ψ Set.univ = ENNReal.ofReal (N * ‖Ψ‖ ^ 2) := by
  rw [densityMeasure, _root_.sum_apply]
  simp_rw [_root_.sum_apply, electronMeasure_univ]
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

instance (Ψ : States) : IsFiniteMeasure (densityMeasure Ψ) :=
  ⟨by rw [densityMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

lemma densityMeasure_absolutelyContinuous (Ψ : States) : densityMeasure Ψ ≪ volume := by
  intro A hA
  rw [densityMeasure, _root_.sum_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [_root_.sum_apply]
  exact Finset.sum_eq_zero fun i _ => electronMeasure_absolutelyContinuous Ψ s i hA

lemma electronDensity_nonneg (Ψ : States) (r : Space 3) : 0 ≤ electronDensity Ψ r :=
  ENNReal.toReal_nonneg

lemma measurable_electronDensity (Ψ : States) : Measurable (electronDensity Ψ) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-- The density recovers the measure it came from. -/
theorem withDensity_electronDensity (Ψ : States) :
    volume.withDensity (fun r => ENNReal.ofReal (electronDensity Ψ r)) = densityMeasure Ψ := by
  refine Eq.trans (withDensity_congr_ae ?_)
    (Measure.withDensity_rnDeriv_eq _ _ (densityMeasure_absolutelyContinuous Ψ))
  filter_upwards [Measure.rnDeriv_lt_top (densityMeasure Ψ) volume] with r hr
  exact ENNReal.ofReal_toReal hr.ne

theorem integrable_electronDensity (Ψ : States) : Integrable (electronDensity Ψ) :=
  Measure.integrable_toReal_rnDeriv

/-- The density integrates to `N ‖Ψ‖²`. -/
theorem integral_electronDensity (Ψ : States) : ∫ r, electronDensity Ψ r = N * ‖Ψ‖ ^ 2 := by
  refine (Measure.integral_toReal_rnDeriv (densityMeasure_absolutelyContinuous Ψ)).trans ?_
  rw [measureReal_def, densityMeasure_univ, ENNReal.toReal_ofReal (by positivity)]

/-- The density determines the density measure, so two states whose densities agree almost
everywhere have equal densities. -/
theorem electronDensity_eq_of_ae_eq {Ψ Φ : States}
    (h : electronDensity Ψ =ᵐ[volume] electronDensity Φ) : electronDensity Ψ = electronDensity Φ := by
  have hc := withDensity_congr_ae (h.fun_comp ENNReal.ofReal)
  have hm : densityMeasure Ψ = densityMeasure Φ :=
    (withDensity_electronDensity Ψ).symm.trans (hc.trans (withDensity_electronDensity Φ))
  unfold electronDensity
  rw [hm]

omit [Fintype S] in
lemma integrable_electronMeasure_iff (Ψ : States) (s : S) (i : Fin N) {v : Space 3 → ℝ}
    (hv : Measurable v) : Integrable v (electronMeasure Ψ s i) ↔
      Integrable (fun x => ‖Ψ s x‖ ^ 2 * v (electronPos x i)) := by
  rw [electronMeasure, integrable_map_measure hv.aestronglyMeasurable
    (measurable_electronPos i).aemeasurable,
    integrable_withDensity_iff_integrable_smul₀' (aemeasurable_enorm_sq Ψ s)
      (.of_forall fun x => by simp)]
  simp

omit [Fintype S] in
lemma integral_electronMeasure (Ψ : States) (s : S) (i : Fin N) {v : Space 3 → ℝ}
    (hv : Measurable v) : ∫ r, v r ∂electronMeasure Ψ s i
      = ∫ x, ‖Ψ s x‖ ^ 2 * v (electronPos x i) := by
  rw [electronMeasure, integral_map (measurable_electronPos i).aemeasurable hv.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ (aemeasurable_enorm_sq Ψ s)
      (.of_forall fun x => by simp)]
  simp

/-- The product of the density with a one-body potential is integrable when the potential is
integrable against each electron's position distribution. -/
theorem integrable_mul_electronDensity (Ψ : States) {v : Space 3 → ℝ} (hv : Measurable v)
    (h : ∀ s i, Integrable fun x => ‖Ψ s x‖ ^ 2 * v (electronPos x i)) :
    Integrable fun r => electronDensity Ψ r * v r := by
  have h1 : Integrable v (densityMeasure Ψ) := by
    rw [densityMeasure, integrable_finsetSum_measure]
    intro s _
    rw [integrable_finsetSum_measure]
    exact fun i _ => (integrable_electronMeasure_iff Ψ s i hv).2 (h s i)
  exact (integrable_rnDeriv_smul_iff (densityMeasure_absolutelyContinuous Ψ)).2 h1

/-- The expectation of a one-body multiplication operator depends on the state only through
its density. -/
theorem integral_mul_electronDensity (Ψ : States) {v : Space 3 → ℝ} (hv : Measurable v)
    (h : ∀ s i, Integrable fun x => ‖Ψ s x‖ ^ 2 * v (electronPos x i)) :
    ∫ r, electronDensity Ψ r * v r
      = ∑ s, ∑ i, ∫ x, ‖Ψ s x‖ ^ 2 * v (electronPos x i) := by
  have h1 : ∀ s i, Integrable v (electronMeasure Ψ s i) := fun s i =>
    (integrable_electronMeasure_iff Ψ s i hv).2 (h s i)
  have h2 : ∫ r, electronDensity Ψ r * v r = ∫ r, v r ∂densityMeasure Ψ :=
    integral_rnDeriv_smul (densityMeasure_absolutelyContinuous Ψ)
  rw [h2, densityMeasure, integral_finsetSum_measure fun s _ =>
    integrable_finsetSum_measure.2 fun i _ => h1 s i]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum_measure fun i _ => h1 s i]
  exact Finset.sum_congr rfl fun i _ => integral_electronMeasure Ψ s i hv

end Density
end SKEFTHawking.DFT
