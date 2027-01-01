import SKEFTHawking.IsingCritical

/-!
# The plus state of the Ising model and long-range order

The model is the zero-field Ising model on `ℤᵈ` of `IsingOrder`, with weight `exp (β s s')` for each
bond and `β ≥ 0`. The spontaneous magnetisation `m = spontMag ι β` is that of `IsingCritical`.

* `tendsto_plusState`, `tendsto_minusState`: the laws in the cubes with plus spins outside converge
  weakly, for the full sequence, to a Gibbs measure `plusState ι β`, and with minus spins to
  `minusState ι β`. The two are exchanged by turning over all spins (`minusState_eq_map`) and have
  mean spin `m` and `-m`.
* `integral_le_plusState`, `minusState_le_integral`: every Gibbs measure lies between the two, for
  the means of continuous increasing functions. So the Gibbs measure is unique if and only if the
  two agree (`existsUnique_iff_plusState_eq_minusState`).
* `plusState_map_translate`: the plus state is invariant under the translations of the lattice.
* `plusState_mem_extremePoints`, `minusState_mem_extremePoints`: both are extreme points of the
  set of Gibbs measures.
* `boxMag_mul_boxMag_le`, `spontMag_sq_le`: by the second Griffiths inequality the two-point
  function is at least the product of the mean spins, in finite regions, and at least `m²` in the
  limit. `integral_spin_mul_le` is a bound in the other direction.
* `tendsto_integral_avgSpin_sq`: in `symState ι β`, the mean of the plus and the minus state, the
  mean square of the average spin in a cube tends to `m²`. In the plus state the average spin tends
  to `m` in mean square (`tendsto_integral_avgSpin_sub_sq`).
* `existsUnique_iff_no_long_range_order`: so, in dimension at least one, the Gibbs measure is
  unique if and only if the mean square of the average spin in `symState ι β` tends to zero.
* `ising_long_range_order`: for `d ≥ 2` and `β` above the critical value, `symState` is a Gibbs
  measure invariant under translations and the spin flip, with two-point function at least `m² > 0`
  at all distances, and it is not an extreme point.

It is not proved that `m` vanishes at the critical value. Nothing is proved about the rate of
convergence, or about whether there are extreme Gibbs measures other than the plus and the minus
state.

The results are classical: Griffiths (J. Math. Phys. 8 (1967) 478) for the inequality, Lebowitz and
Martin-Löf (Commun. Math. Phys. 25 (1972) 276) for the plus and minus states; see Georgii, *Gibbs
Measures and Phase Transitions*, and Friedli and Velenik, *Statistical Mechanics of Lattice
Systems*, Chapter 3. No novelty is claimed.
-/

namespace SKEFTHawking.IsingPlusState

open Finset MeasureTheory IsingContour IsingOrder IsingCritical
open ClassicalIsing (spin)
open Griffiths (spinProd energy)
open MarkovSemigroups (IsGibbsMeasure)
open scoped symmDiff Topology BoundedContinuousFunction

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Continuous functions of the configuration -/

omit [DecidableEq ι] in
/-- A continuous function of the configuration is integrable. -/
private theorem integrable_of_continuous {f : Config ι → ℝ} (hf : Continuous f)
    (μ : Measure (Config ι)) [IsProbabilityMeasure μ] : Integrable f μ :=
  (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩ : Config ι →ᵇ ℝ).integrable μ

omit [Fintype ι] [DecidableEq ι] in
private theorem continuous_not : Continuous fun (τ : Config ι) x => !τ x :=
  continuous_pi fun x => (continuous_of_discreteTopology (f := not)).comp (continuous_apply x)

private theorem spin_mono {a b : Bool} (h : a ≤ b) : spin a ≤ spin b := by
  revert h
  cases a <;> cases b <;> norm_num [spin]

private theorem spin_not (b : Bool) : spin (!b) = -spin b := by cases b <;> norm_num [spin]

private theorem abs_spin_le (b : Bool) : |spin b| ≤ 1 := (ClassicalIsing.abs_spin b).le

omit [DecidableEq ι] in
/-- **Increasing functions determine the law.** Two probability measures on spin configurations
that give the same mean to every continuous increasing function are equal. -/
theorem ext_of_monotone {μ ν : Measure (Config ι)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : Config ι → ℝ, Continuous f → Monotone f → ∫ τ, f τ ∂μ = ∫ τ, f τ ∂ν) : μ = ν := by
  let A : Finset (ι → ℤ) → Set (Config ι) := fun B => {τ | ∀ x ∈ B, τ x = true}
  have hA (B : Finset (ι → ℤ)) : MeasurableSet (A B) := by
    have h1 : A B = ⋂ x ∈ B, {τ : Config ι | τ x = true} := by
      ext τ
      simp [A]
    rw [h1]
    exact B.measurableSet_biInter fun x _ => measurableSet_spin_eq x true
  refine ext_of_generate_finite (Set.range A) ?_ ?_ ?_ (by simp)
  · refine le_antisymm (iSup_le fun x => ?_) (MeasurableSpace.generateFrom_le ?_)
    · refine Measurable.comap_le (@measurable_to_bool _ (MeasurableSpace.generateFrom _) _ ?_)
      refine MeasurableSpace.measurableSet_generateFrom ⟨{x}, ?_⟩
      ext τ
      simp [A]
    · rintro _ ⟨B, rfl⟩
      exact hA B
  · rintro _ ⟨B, rfl⟩ _ ⟨C, rfl⟩ -
    refine ⟨B ∪ C, ?_⟩
    ext τ
    simp only [A, mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
      fun h x hx => hx.elim (h.1 x) (h.2 x)⟩
  · rintro _ ⟨B, rfl⟩
    have hind : ((A B).indicator 1 : Config ι → ℝ) =
        fun τ => ∏ x ∈ B, if τ x = true then 1 else 0 := by
      funext τ
      rw [prod_boole, Set.indicator_apply]
      rfl
    have h1 := h ((A B).indicator 1)
      (by
        rw [hind]
        exact continuous_finsetProd _ fun x _ => (continuous_of_discreteTopology
          (f := fun b : Bool => if b = true then (1 : ℝ) else 0)).comp (continuous_apply x))
      (by
        rw [hind]
        intro σ τ hστ
        refine prod_le_prod₀ (fun x _ => by split_ifs <;> norm_num) fun x _ => ?_
        have h2 := hστ x
        revert h2
        cases σ x <;> cases τ x <;> simp)
    rw [integral_indicator_one (hA B), integral_indicator_one (hA B)] at h1
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1

/-- The conditional laws of the specification as a kernel. -/
private def boxKernel (β : ℝ) (Λ : Finset (ι → ℤ)) :
    ProbabilityTheory.Kernel (Config ι) (Config ι) where
  toFun := boxLaw β Λ
  measurable' := Measure.measurable_of_measurable_coe _ fun A hA => by
    have h : (fun η => boxLaw β Λ η A) = fun η => ENNReal.ofReal (boxLaw β Λ η A).toReal :=
      funext fun η => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [h]
    exact ((isingSpec ι β).measurable_condDist Λ A hA).ennreal_ofReal

private instance (β : ℝ) (Λ : Finset (ι → ℤ)) :
    ProbabilityTheory.IsMarkovKernel (boxKernel β Λ) :=
  ⟨fun η => inferInstanceAs (IsProbabilityMeasure (boxLaw β Λ η))⟩

/-- **Averaging over a finite region** does not change the mean of a continuous function in a Gibbs
measure. The converse is `IsingOrder.isGibbsMeasure_of_integral_mean`. -/
theorem integral_mean {β : ℝ} {μ : Measure (Config ι)} [IsProbabilityMeasure μ]
    (hμ : IsGibbsMeasure (isingSpec ι β) μ) (Λ : Finset (ι → ℤ)) {f : Config ι → ℝ}
    (hf : Continuous f) : ∫ τ, mean β Λ f τ ∂μ = ∫ τ, f τ ∂μ := by
  have hbind : μ.bind (boxKernel β Λ) = μ := Measure.ext fun A hA => by
    rw [Measure.bind_apply hA (boxKernel β Λ).measurable.aemeasurable]
    have hlt : ∫⁻ η, boxKernel β Λ η A ∂μ < ⊤ :=
      (lintegral_mono fun η => (prob_le_one : boxKernel β Λ η A ≤ 1)).trans_lt (by simp)
    refine (ENNReal.toReal_eq_toReal_iff' hlt.ne (measure_ne_top _ _)).1 ?_
    rw [hμ.dlr Λ A hA]
    exact (integral_toReal ((boxKernel β Λ).measurable_coe hA).aemeasurable
      (Filter.Eventually.of_forall fun η => measure_lt_top (boxLaw β Λ η) A)).symm
  have h1 := ProbabilityTheory.Kernel.integral_comp (η := boxKernel β Λ)
    (κ := ProbabilityTheory.Kernel.const Unit μ) (a := ()) (f := f)
    (by
      rw [ProbabilityTheory.Kernel.comp_apply, ProbabilityTheory.Kernel.const_apply, hbind]
      exact integrable_of_continuous hf μ)
  rw [ProbabilityTheory.Kernel.comp_apply, ProbabilityTheory.Kernel.const_apply, hbind] at h1
  rw [h1]
  exact integral_congr_ae (Filter.Eventually.of_forall fun η => (integral_boxLaw β Λ η f).symm)

/-! ### The laws in the cubes converge -/

/-- The law in the region `Λ` with boundary condition `η`, as a probability measure. -/
def boxState (β : ℝ) (Λ : Finset (ι → ℤ)) (η : Config ι) : ProbabilityMeasure (Config ι) :=
  ⟨(isingSpec ι β).condDist Λ η, inferInstance⟩

/-- **The plus state**: the limit of the laws in the cubes with plus spins outside. For `β ≥ 0` the
limit exists, see `tendsto_plusState`. For `β < 0` no convergence is proved and the value is not
meaningful. -/
def plusState (ι : Type*) [Fintype ι] [DecidableEq ι] (β : ℝ) : ProbabilityMeasure (Config ι) :=
  Filter.atTop.limUnder fun n => boxState β (cube ι n) fun _ => true

/-- **The minus state**: the limit of the laws in the cubes with minus spins outside. For `β ≥ 0`
the limit exists, see `tendsto_minusState`. For `β < 0` no convergence is proved and the value is
not meaningful. -/
def minusState (ι : Type*) [Fintype ι] [DecidableEq ι] (β : ℝ) : ProbabilityMeasure (Config ι) :=
  Filter.atTop.limUnder fun n => boxState β (cube ι n) fun _ => false

private theorem integral_boxState (β : ℝ) (Λ : Finset (ι → ℤ)) (η : Config ι) (f : Config ι → ℝ) :
    ∫ τ, f τ ∂(boxState β Λ η : Measure (Config ι)) = mean β Λ f η :=
  integral_boxLaw β Λ η f

private theorem cube_mono {m n : ℕ} (h : m ≤ n) : cube ι m ⊆ cube ι n := by
  have h' : (m : ℤ) ≤ n := Int.ofNat_le.2 h
  exact Icc_subset_Icc (fun _ => neg_le_neg h') fun _ => h'

private theorem tendsto_mean_plus {β : ℝ} (hβ : 0 ≤ β) {f : Config ι → ℝ} (hf : Monotone f) :
    Filter.Tendsto (fun n => mean β (cube ι n) f fun _ => true) Filter.atTop
      (𝓝 (⨅ n, mean β (cube ι n) f fun _ => true)) := by
  refine tendsto_atTop_ciInf (fun m n h => mean_plus_anti hβ (cube_mono h) hf)
    ⟨f fun _ => false, ?_⟩
  rintro _ ⟨n, rfl⟩
  change (f fun _ => false) ≤ mean β (cube ι n) f fun _ => true
  rw [mean, le_div_iff₀ (partition_pos _ _ _), partition, mul_sum]
  refine sum_le_sum fun ξ _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hf fun x => Bool.false_le _) (weight_pos _ _ _).le

/-- If the laws tend to `μ`, the means of a continuous function tend to its mean in `μ`. -/
private theorem tendsto_mean_of_tendsto {β : ℝ} {η : Config ι} {μ : ProbabilityMeasure (Config ι)}
    {L : Filter ℕ} (h : Filter.Tendsto (fun n => boxState β (cube ι n) η) L (𝓝 μ))
    {f : Config ι → ℝ} (hf : Continuous f) : Filter.Tendsto (fun n => mean β (cube ι n) f η) L
      (𝓝 (∫ τ, f τ ∂(μ : Measure (Config ι)))) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h
    (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)).congr
      fun n => integral_boxState β (cube ι n) η f

private theorem exists_tendsto_plus {β : ℝ} (hβ : 0 ≤ β) : ∃ μ : ProbabilityMeasure (Config ι),
    IsGibbsMeasure (isingSpec ι β) (μ : Measure (Config ι)) ∧
      Filter.Tendsto (fun n => boxState β (cube ι n) fun _ => true) Filter.atTop (𝓝 μ) := by
  obtain ⟨μ, hμ, U, hU, hlim⟩ := exists_isGibbsMeasure_limit (ι := ι) β fun _ => true
  refine ⟨μ, hμ, (Filter.tendsto_iff_ultrafilter _ _ _).2 fun V hV => ?_⟩
  obtain ⟨ν, -, hν⟩ := isCompact_univ.ultrafilter_le_nhds
    (V.map fun n => boxState β (cube ι n) fun _ => true) (by simp)
  have h1 : ν = μ := Subtype.ext (ext_of_monotone (μ := (ν : Measure (Config ι)))
    (ν := (μ : Measure (Config ι))) fun f hc hm => by
      have h2 := (tendsto_mean_plus hβ hm).mono_left hU
      have h3 := (hlim (BoundedContinuousFunction.mkOfCompact ⟨f, hc⟩)).congr
        fun n => integral_boxLaw β (cube ι n) _ f
      exact (tendsto_nhds_unique (tendsto_mean_of_tendsto hν hc)
        ((tendsto_mean_plus hβ hm).mono_left hV)).trans (tendsto_nhds_unique h2 h3))
  exact h1 ▸ hν

/-- **Convergence to the plus state.** For `β ≥ 0` the laws in the cubes with plus spins outside
converge weakly, for the full sequence. -/
theorem tendsto_plusState {β : ℝ} (hβ : 0 ≤ β) :
    Filter.Tendsto (fun n => boxState β (cube ι n) fun _ => true) Filter.atTop
      (𝓝 (plusState ι β)) := by
  obtain ⟨μ, -, h⟩ := exists_tendsto_plus (ι := ι) hβ
  rw [plusState, h.limUnder_eq]
  exact h

/-- For `β ≥ 0` the plus state is a Gibbs measure. -/
theorem isGibbsMeasure_plusState {β : ℝ} (hβ : 0 ≤ β) :
    IsGibbsMeasure (isingSpec ι β) (plusState ι β : Measure (Config ι)) := by
  obtain ⟨μ, hμ, h⟩ := exists_tendsto_plus (ι := ι) hβ
  rw [plusState, h.limUnder_eq]
  exact hμ

private theorem boxState_minus (β : ℝ) (Λ : Finset (ι → ℤ)) :
    boxState β Λ (fun _ => false) = (boxState β Λ fun _ => true).map fun (τ : Config ι) x => !τ x :=
  Subtype.ext (ext_of_monotone (μ := (boxState β Λ fun _ => false : Measure (Config ι)))
    (ν := (((boxState β Λ fun _ => true).map fun (τ : Config ι) x => !τ x :
      ProbabilityMeasure (Config ι)) : Measure (Config ι))) fun f hc _ => by
      rw [ProbabilityMeasure.toMeasure_map, integral_map continuous_not.measurable.aemeasurable
        hc.aestronglyMeasurable, integral_boxState, integral_boxState]
      exact mean_not β Λ f fun _ => true)

private theorem tendsto_minus {β : ℝ} (hβ : 0 ≤ β) :
    Filter.Tendsto (fun n => boxState β (cube ι n) fun _ => false) Filter.atTop
      (𝓝 ((plusState ι β).map fun (τ : Config ι) x => !τ x)) := by
  simp only [boxState_minus]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (tendsto_plusState hβ)
    continuous_not

/-- **Convergence to the minus state.** For `β ≥ 0` the laws in the cubes with minus spins outside
converge weakly, for the full sequence. -/
theorem tendsto_minusState {β : ℝ} (hβ : 0 ≤ β) :
    Filter.Tendsto (fun n => boxState β (cube ι n) fun _ => false) Filter.atTop
      (𝓝 (minusState ι β)) := by
  rw [minusState, (tendsto_minus hβ).limUnder_eq]
  exact tendsto_minus hβ

/-- **Spin flip.** For `β ≥ 0` the minus state is the plus state with all spins turned over. -/
theorem minusState_eq_map {β : ℝ} (hβ : 0 ≤ β) : (minusState ι β : Measure (Config ι)) =
    (plusState ι β : Measure (Config ι)).map fun τ x => !τ x := by
  rw [minusState, (tendsto_minus hβ).limUnder_eq, ProbabilityMeasure.toMeasure_map]

/-- Turning over all spins also takes the minus state to the plus state. -/
theorem plusState_eq_map {β : ℝ} (hβ : 0 ≤ β) : (plusState ι β : Measure (Config ι)) =
    (minusState ι β : Measure (Config ι)).map fun τ x => !τ x := by
  have h : ((fun (τ : Config ι) x => !τ x) ∘ fun τ x => !τ x) = id := by
    funext τ x
    exact Bool.not_not _
  rw [minusState_eq_map hβ, Measure.map_map continuous_not.measurable continuous_not.measurable, h,
    Measure.map_id]

/-- For `β ≥ 0` the minus state is a Gibbs measure. -/
theorem isGibbsMeasure_minusState {β : ℝ} (hβ : 0 ≤ β) :
    IsGibbsMeasure (isingSpec ι β) (minusState ι β : Measure (Config ι)) := by
  have h := IsingPhaseTransition.isGibbsMeasure_map_not (isGibbsMeasure_plusState (ι := ι) hβ)
  simpa only [← minusState_eq_map hβ] using h

private theorem integral_minusState {β : ℝ} (hβ : 0 ≤ β) {f : Config ι → ℝ} (hf : Continuous f) :
    ∫ τ, f τ ∂(minusState ι β : Measure (Config ι)) =
      ∫ τ, f (fun x => !τ x) ∂(plusState ι β : Measure (Config ι)) := by
  rw [minusState_eq_map hβ, integral_map continuous_not.measurable.aemeasurable
    hf.aestronglyMeasurable]

/-- For `β ≥ 0` the mean spin in the plus state is the spontaneous magnetisation at every site. -/
theorem integral_spin_plusState {β : ℝ} (hβ : 0 ≤ β) (x : ι → ℤ) :
    ∫ τ, spin (τ x) ∂(plusState ι β : Measure (Config ι)) = spontMag ι β :=
  tendsto_nhds_unique (tendsto_mean_of_tendsto (tendsto_plusState hβ) (continuous_spin x))
    ((tendsto_boxMag hβ x).congr fun n => integral_boxLaw β (cube ι n) _ _)

/-- For `β ≥ 0` the mean spin in the minus state is minus the spontaneous magnetisation at every
site. -/
theorem integral_spin_minusState {β : ℝ} (hβ : 0 ≤ β) (x : ι → ℤ) :
    ∫ τ, spin (τ x) ∂(minusState ι β : Measure (Config ι)) = -spontMag ι β := by
  rw [integral_minusState hβ (continuous_spin x)]
  simp only [spin_not]
  rw [integral_neg, integral_spin_plusState hβ]

/-! ### Every Gibbs measure lies between the two states -/

/-- **The plus state is the largest Gibbs measure.** For `β ≥ 0` the mean of a continuous increasing
function in any Gibbs measure is at most its mean in the plus state. Functions of finitely many
spins are continuous. -/
theorem integral_le_plusState {β : ℝ} (hβ : 0 ≤ β) {μ : Measure (Config ι)} [IsProbabilityMeasure μ]
    (hμ : IsGibbsMeasure (isingSpec ι β) μ) {f : Config ι → ℝ} (hc : Continuous f)
    (hm : Monotone f) : ∫ τ, f τ ∂μ ≤ ∫ τ, f τ ∂(plusState ι β : Measure (Config ι)) := by
  refine ge_of_tendsto' (tendsto_mean_of_tendsto (tendsto_plusState hβ) hc) fun n => ?_
  rw [← integral_mean hμ (cube ι n) hc]
  have h := integral_mono (integrable_of_continuous (continuous_mean β (cube ι n) hc) μ)
    (integrable_const (mean β (cube ι n) f fun _ => true)) fun σ =>
      mean_mono_boundary hβ (cube ι n) hm
        (show σ ≤ (fun _ => true : Config ι) from fun _ => Bool.le_true _)
  simpa using h

/-- **The minus state is the smallest Gibbs measure.** For `β ≥ 0` the mean of a continuous
increasing function in any Gibbs measure is at least its mean in the minus state. -/
theorem minusState_le_integral {β : ℝ} (hβ : 0 ≤ β) {μ : Measure (Config ι)}
    [IsProbabilityMeasure μ] (hμ : IsGibbsMeasure (isingSpec ι β) μ) {f : Config ι → ℝ}
    (hc : Continuous f) (hm : Monotone f) :
    ∫ τ, f τ ∂(minusState ι β : Measure (Config ι)) ≤ ∫ τ, f τ ∂μ := by
  refine le_of_tendsto' (tendsto_mean_of_tendsto (tendsto_minusState hβ) hc) fun n => ?_
  rw [← integral_mean hμ (cube ι n) hc]
  have h := integral_mono (integrable_const (mean β (cube ι n) f fun _ => false))
    (integrable_of_continuous (continuous_mean β (cube ι n) hc) μ) fun σ =>
      mean_mono_boundary hβ (cube ι n) hm
        (show (fun _ => false : Config ι) ≤ σ from fun _ => Bool.false_le _)
  simpa using h

/-- **Uniqueness means that the two states agree.** For `β ≥ 0` there is exactly one Gibbs measure
if and only if the plus state is the minus state. -/
theorem existsUnique_iff_plusState_eq_minusState {β : ℝ} (hβ : 0 ≤ β) :
    (∃! μ : ProbabilityMeasure (Config ι),
      IsGibbsMeasure (isingSpec ι β) (μ : Measure (Config ι))) ↔
        plusState ι β = minusState ι β := by
  refine ⟨fun h => h.unique (isGibbsMeasure_plusState hβ) (isGibbsMeasure_minusState hβ),
    fun h => ⟨plusState ι β, isGibbsMeasure_plusState hβ, fun μ hμ => Subtype.ext ?_⟩⟩
  refine ext_of_monotone (μ := (μ : Measure (Config ι)))
    (ν := (plusState ι β : Measure (Config ι))) fun f hc hm => ?_
  refine le_antisymm (integral_le_plusState hβ hμ hc hm) ?_
  rw [h]
  exact minusState_le_integral hβ hμ hc hm

/-! ### Translations -/

/-- The configuration seen from the site `v`. -/
def translateConf (v : ι → ℤ) (τ : Config ι) : Config ι := fun x => τ (x + v)

omit [Fintype ι] [DecidableEq ι] in
/-- Translations of configurations are continuous. -/
theorem continuous_translateConf (v : ι → ℤ) : Continuous (translateConf v) :=
  continuous_pi fun x => continuous_apply (x + v)

/-- The region `Λ + v`. -/
private def translate (v : ι → ℤ) (Λ : Finset (ι → ℤ)) : Finset (ι → ℤ) :=
  Λ.map (Equiv.addRight v).toEmbedding

omit [Fintype ι] [DecidableEq ι] in
private theorem mem_translate {v : ι → ℤ} {Λ : Finset (ι → ℤ)} {x : ι → ℤ} :
    x ∈ translate v Λ ↔ x - v ∈ Λ := by
  rw [translate, mem_map_equiv, Equiv.addRight_symm, Equiv.coe_addRight, sub_eq_add_neg]

omit [Fintype ι] in
private theorem shift_add (x v : ι → ℤ) (i : ι) (n : ℤ) : shift (x + v) i n = shift x i n + v := by
  simp only [shift]
  abel

private theorem bondSum_translate (v : ι → ℤ) (Λ : Finset (ι → ℤ)) (τ : Config ι) :
    bondSum (translate v Λ) τ = bondSum Λ (translateConf v τ) := by
  unfold bondSum translateConf
  refine sum_nbij' (fun b => (b.1 - v, b.2)) (fun b => (b.1 + v, b.2)) (fun b hb => ?_)
    (fun b hb => ?_) (fun b _ => by simp) (fun b _ => by simp) fun b _ => ?_
  · rw [mem_touching, mem_translate, mem_translate] at hb
    rw [mem_touching]
    rwa [sub_eq_add_neg, shift_add, ← sub_eq_add_neg, ← sub_eq_add_neg]
  · rw [mem_touching, mem_translate, mem_translate, shift_add, add_sub_cancel_right,
      add_sub_cancel_right]
    exact mem_touching.1 hb
  · simp only [← shift_add, sub_add_cancel]

/-- The mean in `Λ + v` of a function seen from `v` is its mean in `Λ`. -/
private theorem mean_translate (β : ℝ) (v : ι → ℤ) (Λ : Finset (ι → ℤ)) (f : Config ι → ℝ)
    (η : Config ι) : mean β (translate v Λ) (fun τ => f (translateConf v τ)) η =
      mean β Λ f (translateConf v η) := by
  let e : Λ ≃ translate v Λ := (Equiv.addRight v).subtypeEquiv fun y => by
    rw [mem_translate, Equiv.coe_addRight, add_sub_cancel_right]
  let E : (translate v Λ → Bool) ≃ (Λ → Bool) := e.symm.arrowCongr (Equiv.refl Bool)
  have hglue (ξ : translate v Λ → Bool) : glue Λ (E ξ) (translateConf v η) =
      translateConf v (glue (translate v Λ) ξ η) := funext fun y => by
    have hiff : y + v ∈ translate v Λ ↔ y ∈ Λ := by rw [mem_translate, add_sub_cancel_right]
    by_cases hy : y ∈ Λ
    · rw [glue_mem _ _ hy, translateConf, glue_mem _ _ (hiff.2 hy)]
      rfl
    · rw [glue_notMem _ _ hy, translateConf, translateConf, glue_notMem _ _ (mt hiff.1 hy)]
  have hsum (F : Config ι → ℝ) : ∑ ξ : translate v Λ → Bool,
      F (translateConf v (glue (translate v Λ) ξ η)) =
        ∑ ξ : Λ → Bool, F (glue Λ ξ (translateConf v η)) := by
    rw [← Equiv.sum_comp E]
    exact sum_congr rfl fun ξ _ => by rw [hglue]
  have hw (τ : Config ι) : weight β (translate v Λ) τ = weight β Λ (translateConf v τ) := by
    rw [weight, weight, bondSum_translate]
  rw [mean, mean, partition, partition]
  simp only [hw]
  rw [hsum (weight β Λ), ← hsum fun τ => weight β Λ τ * f τ]

/-- **Translations map Gibbs measures to Gibbs measures**, for every real `β`. -/
theorem isGibbsMeasure_map_translate {β : ℝ} {μ : Measure (Config ι)} [IsProbabilityMeasure μ]
    (hμ : IsGibbsMeasure (isingSpec ι β) μ) (v : ι → ℤ) :
    IsGibbsMeasure (isingSpec ι β) (μ.map (translateConf v)) := by
  have hT := continuous_translateConf v
  refine isGibbsMeasure_of_integral_mean β _ fun Λ f => ?_
  rw [integral_map hT.measurable.aemeasurable
      (continuous_mean β Λ f.continuous).aestronglyMeasurable,
    integral_map hT.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact (integral_congr_ae (Filter.Eventually.of_forall fun η =>
    (mean_translate β v Λ f η).symm)).trans
      (integral_mean hμ (translate v Λ) (f.continuous.comp hT))

/-- **The plus state is invariant under translations.** -/
theorem plusState_map_translate {β : ℝ} (hβ : 0 ≤ β) (v : ι → ℤ) :
    (plusState ι β : Measure (Config ι)).map (translateConf v) = plusState ι β := by
  have hmono (w : ι → ℤ) : Monotone (translateConf w) := fun _ _ h x => h (x + w)
  have hle (w : ι → ℤ) {f : Config ι → ℝ} (hc : Continuous f) (hm : Monotone f) :
      ∫ τ, f (translateConf w τ) ∂(plusState ι β : Measure (Config ι)) ≤
        ∫ τ, f τ ∂(plusState ι β : Measure (Config ι)) := by
    have h := integral_le_plusState hβ
      (isGibbsMeasure_map_translate (isGibbsMeasure_plusState (ι := ι) hβ) w) hc hm
    rwa [integral_map (continuous_translateConf w).measurable.aemeasurable
      hc.aestronglyMeasurable] at h
  refine ext_of_monotone fun f hc hm => ?_
  rw [integral_map (continuous_translateConf v).measurable.aemeasurable hc.aestronglyMeasurable]
  refine le_antisymm (hle v hc hm) ?_
  have h := hle (-v) (hc.comp (continuous_translateConf v)) (hm.comp (hmono v))
  have hinv (τ : Config ι) : translateConf v (translateConf (-v) τ) = τ := funext fun x => by
    rw [translateConf, translateConf, add_neg_cancel_right]
  simpa only [Function.comp_apply, hinv] using h

/-- The minus state is invariant under translations. -/
theorem minusState_map_translate {β : ℝ} (hβ : 0 ≤ β) (v : ι → ℤ) :
    (minusState ι β : Measure (Config ι)).map (translateConf v) = minusState ι β := by
  have hT := (continuous_translateConf v).measurable
  have hN := (continuous_not (ι := ι)).measurable
  rw [minusState_eq_map hβ, Measure.map_map hT hN]
  conv_rhs => rw [← plusState_map_translate hβ v, Measure.map_map hN hT]
  rfl

/-! ### The two states are extreme points -/

/-- The set of Gibbs measures of the Ising model at inverse temperature `β`. -/
def gibbsStates (ι : Type*) [Fintype ι] [DecidableEq ι] (β : ℝ) : Set (Measure (Config ι)) :=
  {μ | ∃ _ : IsProbabilityMeasure μ, IsGibbsMeasure (isingSpec ι β) μ}

omit [DecidableEq ι] in
/-- If the mean of every increasing function in `ρ` bounds its means in `μ` and `ν` from one side,
and `ρ` is a proper mixture of `μ` and `ν`, then `μ = ρ`. The sign `s` is the side. -/
private theorem eq_of_mixture {ρ μ ν : Measure (Config ι)} [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s t : ℝ} (hs : s ≠ 0) (h0 : 0 < t)
    (h1 : t < 1) (h : ρ = ENNReal.ofReal t • μ + ENNReal.ofReal (1 - t) • ν)
    (hμ : ∀ f : Config ι → ℝ, Continuous f → Monotone f →
      0 ≤ s * (∫ τ, f τ ∂ρ - ∫ τ, f τ ∂μ))
    (hν : ∀ f : Config ι → ℝ, Continuous f → Monotone f →
      0 ≤ s * (∫ τ, f τ ∂ρ - ∫ τ, f τ ∂ν)) : μ = ρ := by
  refine ext_of_monotone fun f hc hm => ?_
  have h2 : ∫ τ, f τ ∂ρ = t * ∫ τ, f τ ∂μ + (1 - t) * ∫ τ, f τ ∂ν := by
    conv_lhs => rw [h]
    rw [integral_add_measure
      ((integrable_of_continuous hc μ).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_of_continuous hc ν).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal h0.le,
      ENNReal.toReal_ofReal (sub_pos.2 h1).le, smul_eq_mul, smul_eq_mul]
  have h3 := hμ f hc hm
  have h4 := hν f hc hm
  generalize ∫ τ, f τ ∂ρ = r at *
  generalize ∫ τ, f τ ∂μ = a at *
  generalize ∫ τ, f τ ∂ν = b at *
  have h5 : t * (s * (r - a)) + (1 - t) * (s * (r - b)) = 0 := by
    rw [h2]
    ring
  have h6 := mul_nonneg h0.le h3
  have h7 := mul_nonneg (sub_pos.2 h1).le h4
  have h8 : t * (s * (r - a)) = 0 := by linarith
  have h9 := (mul_eq_zero.1 ((mul_eq_zero.1 h8).resolve_left h0.ne')).resolve_left hs
  linarith

/-- **The plus state is not a mixture.** For `β ≥ 0`, if the plus state is `t μ + (1 - t) ν` with
Gibbs measures `μ` and `ν` and `0 < t < 1`, then both are the plus state. -/
theorem eq_plusState_of_mixture {β t : ℝ} (hβ : 0 ≤ β) (h0 : 0 < t) (h1 : t < 1)
    {μ ν : Measure (Config ι)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsGibbsMeasure (isingSpec ι β) μ) (hν : IsGibbsMeasure (isingSpec ι β) ν)
    (h : (plusState ι β : Measure (Config ι)) =
      ENNReal.ofReal t • μ + ENNReal.ofReal (1 - t) • ν) :
    μ = plusState ι β ∧ ν = plusState ι β := by
  have key {ρ : Measure (Config ι)} [IsProbabilityMeasure ρ]
      (hρ : IsGibbsMeasure (isingSpec ι β) ρ) (f : Config ι → ℝ) (hc : Continuous f)
      (hm : Monotone f) :
      0 ≤ 1 * (∫ τ, f τ ∂(plusState ι β : Measure (Config ι)) - ∫ τ, f τ ∂ρ) := by
    rw [one_mul, sub_nonneg]
    exact integral_le_plusState hβ hρ hc hm
  exact ⟨eq_of_mixture one_ne_zero h0 h1 h (key hμ) (key hν),
    eq_of_mixture one_ne_zero (sub_pos.2 h1) (sub_lt_self _ h0)
      (by rw [sub_sub_cancel, add_comm]; exact h) (key hν) (key hμ)⟩

/-- **The minus state is not a mixture.** For `β ≥ 0`, if the minus state is `t μ + (1 - t) ν` with
Gibbs measures `μ` and `ν` and `0 < t < 1`, then both are the minus state. -/
theorem eq_minusState_of_mixture {β t : ℝ} (hβ : 0 ≤ β) (h0 : 0 < t) (h1 : t < 1)
    {μ ν : Measure (Config ι)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsGibbsMeasure (isingSpec ι β) μ) (hν : IsGibbsMeasure (isingSpec ι β) ν)
    (h : (minusState ι β : Measure (Config ι)) =
      ENNReal.ofReal t • μ + ENNReal.ofReal (1 - t) • ν) :
    μ = minusState ι β ∧ ν = minusState ι β := by
  have key {ρ : Measure (Config ι)} [IsProbabilityMeasure ρ]
      (hρ : IsGibbsMeasure (isingSpec ι β) ρ) (f : Config ι → ℝ) (hc : Continuous f)
      (hm : Monotone f) :
      0 ≤ -1 * (∫ τ, f τ ∂(minusState ι β : Measure (Config ι)) - ∫ τ, f τ ∂ρ) := by
    rw [neg_one_mul, neg_sub, sub_nonneg]
    exact minusState_le_integral hβ hρ hc hm
  have hs : (-1 : ℝ) ≠ 0 := by norm_num
  exact ⟨eq_of_mixture hs h0 h1 h (key hμ) (key hν),
    eq_of_mixture hs (sub_pos.2 h1) (sub_lt_self _ h0)
      (by rw [sub_sub_cancel, add_comm]; exact h) (key hν) (key hμ)⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A point of an open segment of measures as a mixture with real weights. -/
private theorem mixture_of_mem_openSegment {ρ μ ν : Measure (Config ι)}
    (h : ρ ∈ openSegment NNReal μ ν) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ρ = ENNReal.ofReal t • μ + ENNReal.ofReal (1 - t) • ν := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  have h1 : (a : ℝ) + b = 1 := by exact_mod_cast hab
  have hb' : (0 : ℝ) < b := hb
  refine ⟨a, ha, by linarith, ?_⟩
  rw [show 1 - (a : ℝ) = b by linarith, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  rfl

/-- **The plus state is extremal**: for `β ≥ 0` it is an extreme point of the set of Gibbs
measures. -/
theorem plusState_mem_extremePoints {β : ℝ} (hβ : 0 ≤ β) :
    (plusState ι β : Measure (Config ι)) ∈ Set.extremePoints NNReal (gibbsStates ι β) := by
  refine ⟨⟨inferInstance, isGibbsMeasure_plusState hβ⟩, ?_⟩
  rintro μ ⟨_, hμ⟩ ν ⟨_, hν⟩ h
  obtain ⟨t, h0, h1, h2⟩ := mixture_of_mem_openSegment h
  exact (eq_plusState_of_mixture hβ h0 h1 hμ hν h2).1

/-- **The minus state is extremal**: for `β ≥ 0` it is an extreme point of the set of Gibbs
measures. -/
theorem minusState_mem_extremePoints {β : ℝ} (hβ : 0 ≤ β) :
    (minusState ι β : Measure (Config ι)) ∈ Set.extremePoints NNReal (gibbsStates ι β) := by
  refine ⟨⟨inferInstance, isGibbsMeasure_minusState hβ⟩, ?_⟩
  rintro μ ⟨_, hμ⟩ ν ⟨_, hν⟩ h
  obtain ⟨t, h0, h1, h2⟩ := mixture_of_mem_openSegment h
  exact (eq_minusState_of_mixture hβ h0 h1 hμ hν h2).1

/-! ### The two-point function -/

/-- The site `x` as a subset of `Λ`, empty if `x` is outside. -/
private def site (Λ : Finset (ι → ℤ)) (x : ι → ℤ) : Finset Λ :=
  ({x} : Finset (ι → ℤ)).subtype (· ∈ Λ)

omit [DecidableEq ι] in
private theorem spin_glue (Λ : Finset (ι → ℤ)) (ξ : Λ → Bool) (x : ι → ℤ) :
    spin (glue Λ ξ (fun _ => true) x) = spinProd (site Λ x) ξ := by
  by_cases hx : x ∈ Λ
  · have h : site Λ x = {⟨x, hx⟩} := by
      ext y
      rw [site, mem_subtype, mem_singleton, mem_singleton, Subtype.ext_iff]
    rw [glue_mem _ _ hx, h, spinProd, prod_singleton]
  · have h : site Λ x = ∅ := by
      ext y
      rw [site, mem_subtype, mem_singleton]
      exact iff_of_false (fun h => hx (h ▸ y.2)) (notMem_empty y)
    rw [glue_notMem _ _ hx, h, spinProd, prod_empty]
    norm_num [spin]

private theorem weight_glue (β : ℝ) (Λ : Finset (ι → ℤ)) (ξ : Λ → Bool) :
    weight β Λ (glue Λ ξ fun _ => true) = Real.exp (energy (touching Λ)
      (fun b => site Λ b.1 ∆ site Λ (shift b.1 b.2 1)) (fun _ => β) ξ) := by
  rw [weight, bondSum, energy, mul_sum]
  refine congrArg _ (sum_congr rfl fun b _ => ?_)
  rw [spin_glue, spin_glue, Griffiths.spinProd_mul]

/-- **Second Griffiths inequality in a finite region.** For `β ≥ 0` and plus spins outside, the mean
of the product of two spins is at least the product of their means. -/
theorem boxMag_mul_boxMag_le {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset (ι → ℤ)) (x y : ι → ℤ) :
    boxMag β Λ x * boxMag β Λ y ≤
      ∫ τ, spin (τ x) * spin (τ y) ∂((isingSpec ι β).condDist Λ fun _ => true) := by
  have h := Griffiths.griffiths_second (touching Λ)
    (fun b => site Λ b.1 ∆ site Λ (shift b.1 b.2 1)) (J := fun _ => β) (fun _ _ => hβ)
    (site Λ x) (site Λ y)
  rw [boxMag, boxMag, isingSpec_condDist, integral_boxLaw, integral_boxLaw, integral_boxLaw]
  unfold mean partition
  simp only [weight_glue, spin_glue]
  exact h

omit [Fintype ι] [DecidableEq ι] in
private theorem continuous_spin_mul (x y : ι → ℤ) :
    Continuous fun τ : Config ι => spin (τ x) * spin (τ y) :=
  (continuous_spin x).mul (continuous_spin y)

/-- **Lower bound for the two-point function.** For `β ≥ 0` the two-point function of the plus
state is at least the square of the spontaneous magnetisation, for every pair of sites. -/
theorem spontMag_sq_le {β : ℝ} (hβ : 0 ≤ β) (x y : ι → ℤ) : spontMag ι β ^ 2 ≤
    ∫ τ, spin (τ x) * spin (τ y) ∂(plusState ι β : Measure (Config ι)) := by
  rw [pow_two]
  refine le_of_tendsto_of_tendsto' ((tendsto_boxMag hβ x).mul (tendsto_boxMag hβ y))
    (tendsto_mean_of_tendsto (tendsto_plusState hβ) (continuous_spin_mul x y)) fun n => ?_
  exact (boxMag_mul_boxMag_le hβ (cube ι n) x y).trans_eq (integral_boxLaw β (cube ι n) _ _)

/-- A factor that depends only on the spins outside `Λ` can be taken out of the mean. -/
private theorem mean_mul_left (β : ℝ) (Λ : Finset (ι → ℤ)) (g : Bool → ℝ) (f : Config ι → ℝ)
    {y : ι → ℤ} (hy : y ∉ Λ) (η : Config ι) :
    mean β Λ (fun τ => g (τ y) * f τ) η = g (η y) * mean β Λ f η := by
  unfold mean
  rw [mul_div_assoc', mul_sum]
  refine congrArg (· / _) (sum_congr rfl fun ξ _ => ?_)
  simp only [glue_notMem _ _ hy]
  ring

/-- **Upper bound for the two-point function.** Let `β ≥ 0`, and let `y` lie outside the finite
region `Λ`. In the plus state the mean of the product of the spins at `x` and `y` is at most
`b (1 + m) - m`, where `b` is the mean spin at `x` in `Λ` with plus spins outside and `m` the
spontaneous magnetisation. For `b = m` this is `m²`. -/
theorem integral_spin_mul_le {β : ℝ} (hβ : 0 ≤ β) {Λ : Finset (ι → ℤ)} (x : ι → ℤ) {y : ι → ℤ}
    (hy : y ∉ Λ) : ∫ τ, spin (τ x) * spin (τ y) ∂(plusState ι β : Measure (Config ι)) ≤
      boxMag β Λ x * (1 + spontMag ι β) - spontMag ι β := by
  have hμ := isGibbsMeasure_plusState (ι := ι) hβ
  have hi {f : Config ι → ℝ} (hf : Continuous f) :=
    integrable_of_continuous hf (plusState ι β : Measure (Config ι))
  have hc1 : Continuous fun τ : Config ι => 1 + spin (τ y) :=
    continuous_const.add (continuous_spin y)
  have h1 := integral_mean hμ Λ (hc1.mul (continuous_spin x))
  have h2 : ∫ τ, mean β Λ (fun τ => (1 + spin (τ y)) * spin (τ x)) τ
      ∂(plusState ι β : Measure (Config ι)) ≤
        ∫ τ, (1 + spin (τ y)) * boxMag β Λ x ∂(plusState ι β : Measure (Config ι)) := by
    refine integral_mono (hi (continuous_mean β Λ (hc1.mul (continuous_spin x))))
      (hi (hc1.mul continuous_const)) fun η => ?_
    change mean β Λ (fun τ => (1 + spin (τ y)) * spin (τ x)) η ≤ (1 + spin (η y)) * boxMag β Λ x
    rw [mean_mul_left β Λ (fun b => 1 + spin b) (fun τ => spin (τ x)) hy]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith [neg_le_of_abs_le (abs_spin_le (η y))])
    have h3 := (le_abs_self _).trans
      (abs_integral_spin_le_boxMag (abs_of_nonneg hβ).le Λ x η)
    rwa [isingSpec_condDist, integral_boxLaw] at h3
  have h4 : ∫ τ, (1 + spin (τ y)) * boxMag β Λ x ∂(plusState ι β : Measure (Config ι)) =
      (1 + spontMag ι β) * boxMag β Λ x := by
    rw [integral_mul_const, integral_add (integrable_const _) (hi (continuous_spin y)),
      integral_spin_plusState hβ, integral_const, probReal_univ, one_smul]
  have h5 : ∫ τ, (1 + spin (τ y)) * spin (τ x) ∂(plusState ι β : Measure (Config ι)) =
      spontMag ι β + ∫ τ, spin (τ x) * spin (τ y) ∂(plusState ι β : Measure (Config ι)) := by
    rw [← integral_spin_plusState hβ x,
      ← integral_add (hi (continuous_spin x)) (hi (continuous_spin_mul x y))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun τ => by ring)
  change _ = ∫ τ, (1 + spin (τ y)) * spin (τ x) ∂(plusState ι β : Measure (Config ι)) at h1
  rw [h4] at h2
  linarith [h1.symm.trans_le h2]

/-- The upper bound with a cube around `x`: it does not depend on the site. -/
private theorem integral_spin_mul_le_cube {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) {x y : ι → ℤ}
    (h : y - x ∉ cube ι k) :
    ∫ τ, spin (τ x) * spin (τ y) ∂(plusState ι β : Measure (Config ι)) ≤
      boxMag β (cube ι k) 0 * (1 + spontMag ι β) - spontMag ι β := by
  have h1 := integral_spin_mul_le hβ x (Λ := translate x (cube ι k)) (y := y)
    (mt mem_translate.1 h)
  have h2 : boxMag β (translate x (cube ι k)) x = boxMag β (cube ι k) 0 := by
    rw [boxMag, boxMag, isingSpec_condDist, isingSpec_condDist, integral_boxLaw, integral_boxLaw]
    have h3 := mean_translate β x (cube ι k) (fun τ => spin (τ 0)) fun _ => true
    simp only [translateConf, zero_add] at h3
    exact h3
  rwa [h2] at h1

/-! ### The average spin in a cube -/

/-- The average of the spins in the cube of side `2 n + 1`. -/
def avgSpin (n : ℕ) (τ : Config ι) : ℝ := (∑ x ∈ cube ι n, spin (τ x)) / (cube ι n).card

private theorem card_cube_pos (n : ℕ) : 0 < ((cube ι n).card : ℝ) :=
  Nat.cast_pos.2 (card_pos.2 (nonempty_Icc.2 fun _ => by
    change -(n : ℤ) ≤ n
    omega))

private theorem tendsto_card_cube [Nonempty ι] :
    Filter.Tendsto (fun n => ((cube ι n).card : ℝ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  rw [cube, Pi.card_Icc, Nat.cast_le]
  simp only [Int.card_Icc, prod_const]
  refine le_trans ?_ (Nat.le_self_pow (card_ne_zero.2 univ_nonempty) _)
  omega

private theorem continuous_avgSpin (n : ℕ) : Continuous (avgSpin (ι := ι) n) :=
  (continuous_finsetSum _ fun x _ => continuous_spin x).div_const _

private theorem integral_avgSpin_sq (μ : Measure (Config ι)) [IsProbabilityMeasure μ] (n : ℕ) :
    ∫ τ, avgSpin n τ ^ 2 ∂μ = (∑ x ∈ cube ι n, ∑ y ∈ cube ι n,
      ∫ τ, spin (τ x) * spin (τ y) ∂μ) / (cube ι n).card ^ 2 := by
  have h (τ : Config ι) : avgSpin n τ ^ 2 =
      (∑ x ∈ cube ι n, ∑ y ∈ cube ι n, spin (τ x) * spin (τ y)) / (cube ι n).card ^ 2 := by
    rw [avgSpin, div_pow, pow_two (∑ x ∈ cube ι n, spin (τ x)), sum_mul_sum]
  simp only [h]
  rw [integral_div, integral_finsetSum _ fun x _ => integrable_of_continuous
    (continuous_finsetSum _ fun y _ => continuous_spin_mul x y) μ]
  exact congrArg (· / _) (sum_congr rfl fun x _ =>
    integral_finsetSum _ fun y _ => integrable_of_continuous (continuous_spin_mul x y) μ)

/-- If all two-point functions are at least `c`, so is the mean square of the average spin. -/
private theorem le_integral_avgSpin_sq {μ : Measure (Config ι)} [IsProbabilityMeasure μ] {c : ℝ}
    (h : ∀ x y, c ≤ ∫ τ, spin (τ x) * spin (τ y) ∂μ) (n : ℕ) : c ≤ ∫ τ, avgSpin n τ ^ 2 ∂μ := by
  rw [integral_avgSpin_sq, le_div_iff₀ (pow_pos (card_cube_pos n) 2)]
  calc c * ((cube ι n).card : ℝ) ^ 2 = ∑ _x ∈ cube ι n, ∑ _y ∈ cube ι n, c := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
        ring
    _ ≤ _ := sum_le_sum fun x _ => sum_le_sum fun y _ => h x y

/-- If the two-point function is at most `c ≥ 0` for sites that do not lie in a common cube of side
`2 k + 1`, the mean square of the average spin is at most `c` plus a term that tends to zero. -/
private theorem integral_avgSpin_sq_le {μ : Measure (Config ι)} [IsProbabilityMeasure μ] {c : ℝ}
    (hc : 0 ≤ c) (k : ℕ)
    (h : ∀ x y : ι → ℤ, y - x ∉ cube ι k → ∫ τ, spin (τ x) * spin (τ y) ∂μ ≤ c) (n : ℕ) :
    ∫ τ, avgSpin n τ ^ 2 ∂μ ≤ c + (cube ι k).card / (cube ι n).card := by
  have hN := card_cube_pos (ι := ι) n
  have h1 (x y : ι → ℤ) : ∫ τ, spin (τ x) * spin (τ y) ∂μ ≤
      c + if y - x ∈ cube ι k then 1 else 0 := by
    split_ifs with hxy
    · have h2 := integral_mono (integrable_of_continuous (continuous_spin_mul x y) μ)
        (integrable_const (1 : ℝ)) fun τ => (le_abs_self _).trans (by
          rw [abs_mul, ClassicalIsing.abs_spin, ClassicalIsing.abs_spin, one_mul])
      rw [integral_const, probReal_univ, one_smul] at h2
      linarith
    · rw [add_zero]
      exact h x y hxy
  have h2 (x : ι → ℤ) : ∑ y ∈ cube ι n, ∫ τ, spin (τ x) * spin (τ y) ∂μ ≤
      (cube ι n).card * c + (cube ι k).card := by
    refine (sum_le_sum fun y _ => h1 x y).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole]
    refine add_le_add_right (Nat.cast_le.2 (card_le_card_of_injOn (fun y => y - x)
      (fun y hy => (mem_filter.1 hy).2) fun _ _ _ _ h => sub_left_injective h)) _
  rw [integral_avgSpin_sq, div_le_iff₀ (pow_pos hN 2)]
  calc _ ≤ ∑ _x ∈ cube ι n, ((cube ι n).card * c + (cube ι k).card : ℝ) :=
        sum_le_sum fun x _ => h2 x
    _ = _ := by
        rw [sum_const, nsmul_eq_mul]
        field_simp

/-- **The mean square of the average spin.** For `β ≥ 0` in dimension at least one, the mean square
of the average spin in a cube, in the plus state, tends to the square of the spontaneous
magnetisation. -/
theorem tendsto_integral_avgSpin_sq_plusState [Nonempty ι] {β : ℝ} (hβ : 0 ≤ β) :
    Filter.Tendsto (fun n => ∫ τ, avgSpin n τ ^ 2 ∂(plusState ι β : Measure (Config ι)))
      Filter.atTop (𝓝 (spontMag ι β ^ 2)) := by
  have hm := spontMag_nonneg (ι := ι) hβ
  have hb : Filter.Tendsto
      (fun k => boxMag β (cube ι k) 0 * (1 + spontMag ι β) - spontMag ι β) Filter.atTop
        (𝓝 (spontMag ι β ^ 2)) := by
    have h := ((tendsto_boxMag (ι := ι) hβ 0).mul_const (1 + spontMag ι β)).sub_const
      (spontMag ι β)
    rwa [show spontMag ι β * (1 + spontMag ι β) - spontMag ι β = spontMag ι β ^ 2 by ring] at h
  refine tendsto_order.2 ⟨fun a ha => Filter.Eventually.of_forall fun n =>
    ha.trans_le (le_integral_avgSpin_sq (spontMag_sq_le hβ) n), fun a ha => ?_⟩
  obtain ⟨k, hk⟩ := (hb.eventually_lt_const ha).exists
  have hk0 : 0 ≤ boxMag β (cube ι k) 0 * (1 + spontMag ι β) - spontMag ι β := by
    have h1 : spontMag ι β ≤ boxMag β (cube ι k) 0 :=
      (show Antitone fun n => boxMag β (cube ι n) 0 from
        fun _ _ h => boxMag_anti hβ (cube_mono h) 0).le_of_tendsto (tendsto_boxMag hβ 0) k
    nlinarith
  have h1 : Filter.Tendsto (fun n => boxMag β (cube ι k) 0 * (1 + spontMag ι β) - spontMag ι β +
      (cube ι k).card / (cube ι n).card) Filter.atTop
        (𝓝 (boxMag β (cube ι k) 0 * (1 + spontMag ι β) - spontMag ι β + 0)) :=
    (tendsto_card_cube.const_div_atTop _).const_add _
  rw [add_zero] at h1
  filter_upwards [h1.eventually_lt_const hk] with n hn
  exact (integral_avgSpin_sq_le hk0 k (fun x y => integral_spin_mul_le_cube hβ k) n).trans_lt hn

/-- **The average spin in the plus state.** For `β ≥ 0` in dimension at least one, the average spin
in a cube tends in mean square to the spontaneous magnetisation. -/
theorem tendsto_integral_avgSpin_sub_sq [Nonempty ι] {β : ℝ} (hβ : 0 ≤ β) :
    Filter.Tendsto (fun n => ∫ τ, (avgSpin n τ - spontMag ι β) ^ 2
      ∂(plusState ι β : Measure (Config ι))) Filter.atTop (𝓝 0) := by
  have h := (tendsto_integral_avgSpin_sq_plusState (ι := ι) hβ).sub_const (spontMag ι β ^ 2)
  rw [sub_self] at h
  refine h.congr fun n => ?_
  have hi {f : Config ι → ℝ} (hf : Continuous f) :=
    integrable_of_continuous hf (plusState ι β : Measure (Config ι))
  have hc := continuous_avgSpin (ι := ι) n
  have hmean : ∫ τ, avgSpin n τ ∂(plusState ι β : Measure (Config ι)) = spontMag ι β := by
    unfold avgSpin
    rw [integral_div, integral_finsetSum _ fun x _ => hi (continuous_spin x),
      sum_congr rfl fun x _ => integral_spin_plusState hβ x, sum_const, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (card_cube_pos n).ne']
  have he (τ : Config ι) : (avgSpin n τ - spontMag ι β) ^ 2 =
      avgSpin n τ ^ 2 - 2 * spontMag ι β * avgSpin n τ + spontMag ι β ^ 2 := by ring
  simp only [he]
  have hc1 : Continuous fun τ => 2 * spontMag ι β * avgSpin n τ := continuous_const.mul hc
  have hc2 : Continuous fun τ => avgSpin n τ ^ 2 := hc.pow 2
  have hc3 : Continuous fun τ => avgSpin n τ ^ 2 - 2 * spontMag ι β * avgSpin n τ := hc2.sub hc1
  rw [integral_add (hi hc3) (integrable_const _), integral_sub (hi hc2) (hi hc1),
    integral_const_mul, hmean, integral_const, probReal_univ, one_smul]
  ring

/-! ### The symmetric mixture -/

/-- **The symmetric state**: the mean of the plus state and the minus state. -/
def symState (ι : Type*) [Fintype ι] [DecidableEq ι] (β : ℝ) : Measure (Config ι) :=
  (2⁻¹ : NNReal) • (plusState ι β : Measure (Config ι)) +
    (2⁻¹ : NNReal) • (minusState ι β : Measure (Config ι))

private theorem half_add_half : (2⁻¹ : NNReal) + 2⁻¹ = 1 := by
  rw [← two_mul, mul_inv_cancel₀ two_ne_zero]

instance isProbabilityMeasure_symState (β : ℝ) : IsProbabilityMeasure (symState ι β) := by
  constructor
  rw [symState, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, measure_univ,
    measure_univ, ← add_smul, half_add_half, one_smul]

/-- Means in the symmetric state are the means of those in the plus and the minus state. -/
theorem integral_symState (β : ℝ) {f : Config ι → ℝ} (hf : Continuous f) :
    ∫ τ, f τ ∂(symState ι β) = (∫ τ, f τ ∂(plusState ι β : Measure (Config ι)) +
      ∫ τ, f τ ∂(minusState ι β : Measure (Config ι))) / 2 := by
  rw [symState, integral_add_measure
    ((integrable_of_continuous hf _).smul_measure_nnreal)
    ((integrable_of_continuous hf _).smul_measure_nnreal),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  simp only [NNReal.smul_def, NNReal.coe_inv, NNReal.coe_ofNat, smul_eq_mul]
  ring

/-- For `β ≥ 0` the symmetric state is a Gibbs measure. -/
theorem isGibbsMeasure_symState {β : ℝ} (hβ : 0 ≤ β) :
    IsGibbsMeasure (isingSpec ι β) (symState ι β) :=
  isGibbsMeasure_of_integral_mean β _ fun Λ f => by
    rw [integral_symState β (continuous_mean β Λ f.continuous), integral_symState β f.continuous,
      integral_mean (isGibbsMeasure_plusState hβ) Λ f.continuous,
      integral_mean (isGibbsMeasure_minusState hβ) Λ f.continuous]

/-- For `β ≥ 0` the symmetric state is invariant under translations. -/
theorem symState_map_translate {β : ℝ} (hβ : 0 ≤ β) (v : ι → ℤ) :
    (symState ι β).map (translateConf v) = symState ι β := by
  have hT := (continuous_translateConf v).measurable
  rw [symState, Measure.map_add _ _ hT, Measure.map_smul _ hT.aemeasurable,
    Measure.map_smul _ hT.aemeasurable, plusState_map_translate hβ, minusState_map_translate hβ]

/-- For `β ≥ 0` the symmetric state is invariant under turning over all spins. -/
theorem symState_map_not {β : ℝ} (hβ : 0 ≤ β) :
    (symState ι β).map (fun τ x => !τ x) = symState ι β := by
  have hN := (continuous_not (ι := ι)).measurable
  rw [symState, Measure.map_add _ _ hN, Measure.map_smul _ hN.aemeasurable,
    Measure.map_smul _ hN.aemeasurable, ← minusState_eq_map hβ, ← plusState_eq_map hβ, add_comm]

/-- For `β ≥ 0` the mean spin in the symmetric state is zero at every site. -/
theorem integral_spin_symState {β : ℝ} (hβ : 0 ≤ β) (x : ι → ℤ) :
    ∫ τ, spin (τ x) ∂(symState ι β) = 0 := by
  rw [integral_symState β (continuous_spin x), integral_spin_plusState hβ,
    integral_spin_minusState hβ, add_neg_cancel, zero_div]

/-- The two-point function of the symmetric state is that of the plus state. -/
theorem integral_spin_mul_symState {β : ℝ} (hβ : 0 ≤ β) (x y : ι → ℤ) :
    ∫ τ, spin (τ x) * spin (τ y) ∂(symState ι β) =
      ∫ τ, spin (τ x) * spin (τ y) ∂(plusState ι β : Measure (Config ι)) := by
  rw [integral_symState β (continuous_spin_mul x y),
    integral_minusState hβ (continuous_spin_mul x y)]
  simp only [spin_not, neg_mul_neg]
  ring

private theorem integral_avgSpin_sq_symState {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    ∫ τ, avgSpin n τ ^ 2 ∂(symState ι β) =
      ∫ τ, avgSpin n τ ^ 2 ∂(plusState ι β : Measure (Config ι)) := by
  rw [integral_avgSpin_sq, integral_avgSpin_sq]
  simp only [integral_spin_mul_symState hβ]

/-- **Lower bound for the mean square of the average spin.** For `β ≥ 0` the mean square of the
average spin in every cube, in the symmetric state, is at least the square of the spontaneous
magnetisation. -/
theorem spontMag_sq_le_integral_avgSpin_sq {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    spontMag ι β ^ 2 ≤ ∫ τ, avgSpin n τ ^ 2 ∂(symState ι β) := by
  rw [integral_avgSpin_sq_symState hβ]
  exact le_integral_avgSpin_sq (spontMag_sq_le hβ) n

/-- **The long-range order parameter.** For `β ≥ 0` in dimension at least one, the mean square of
the average spin in a cube, in the symmetric state, tends to the square of the spontaneous
magnetisation. -/
theorem tendsto_integral_avgSpin_sq [Nonempty ι] {β : ℝ} (hβ : 0 ≤ β) :
    Filter.Tendsto (fun n => ∫ τ, avgSpin n τ ^ 2 ∂(symState ι β)) Filter.atTop
      (𝓝 (spontMag ι β ^ 2)) := by
  simp only [integral_avgSpin_sq_symState hβ]
  exact tendsto_integral_avgSpin_sq_plusState hβ

/-- **Uniqueness means no long-range order.** For `β ≥ 0` in dimension at least one, there is
exactly one Gibbs measure if and only if the mean square of the average spin in a cube tends to zero
in the symmetric state. Dimension zero is excluded: there is one site, and the square of its spin is
one. -/
theorem existsUnique_iff_no_long_range_order [Nonempty ι] {β : ℝ} (hβ : 0 ≤ β) :
    (∃! μ : ProbabilityMeasure (Config ι),
      IsGibbsMeasure (isingSpec ι β) (μ : Measure (Config ι))) ↔
        Filter.Tendsto (fun n => ∫ τ, avgSpin n τ ^ 2 ∂(symState ι β)) Filter.atTop (𝓝 0) := by
  have h := tendsto_integral_avgSpin_sq (ι := ι) hβ
  rw [existsUnique_iff_spontMag_eq_zero hβ]
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rwa [h0, zero_pow two_ne_zero] at h
  · exact pow_eq_zero_iff two_ne_zero |>.1 (tendsto_nhds_unique h h0)

/-- If the spontaneous magnetisation is zero, the mean square of the average spin in a cube tends to
zero in every Gibbs measure, for `β ≥ 0` in dimension at least one. In dimension one this holds for
every `β ≥ 0` (`spontMag_dim_one`). -/
theorem tendsto_integral_avgSpin_sq_zero_of_spontMag [Nonempty ι] {β : ℝ} (hβ : 0 ≤ β)
    (h0 : spontMag ι β = 0) {μ : ProbabilityMeasure (Config ι)}
    (hμ : IsGibbsMeasure (isingSpec ι β) (μ : Measure (Config ι))) :
    Filter.Tendsto (fun n => ∫ τ, avgSpin n τ ^ 2 ∂(μ : Measure (Config ι))) Filter.atTop
      (𝓝 0) := by
  have h1 := tendsto_integral_avgSpin_sq_plusState (ι := ι) hβ
  rw [h0, zero_pow two_ne_zero] at h1
  rwa [((existsUnique_iff_spontMag_eq_zero hβ).2 h0).unique hμ (isGibbsMeasure_plusState hβ)]

/-- **No long-range order below the critical value.** For `d ≥ 2` and `0 ≤ β` below the critical
value, the mean square of the average spin in a cube tends to zero in every Gibbs measure. (There is
only one.) -/
theorem tendsto_integral_avgSpin_sq_zero [Nontrivial ι] {β : ℝ} (hβ : 0 ≤ β)
    (h : β < criticalBeta ι) {μ : ProbabilityMeasure (Config ι)}
    (hμ : IsGibbsMeasure (isingSpec ι β) (μ : Measure (Config ι))) :
    Filter.Tendsto (fun n => ∫ τ, avgSpin n τ ^ 2 ∂(μ : Measure (Config ι))) Filter.atTop
      (𝓝 0) :=
  tendsto_integral_avgSpin_sq_zero_of_spontMag hβ (spontMag_eq_zero_of_lt_criticalBeta hβ h) hμ

/-- If the spontaneous magnetisation is not zero, the symmetric state is not an extreme point of the
set of Gibbs measures. -/
theorem symState_notMem_extremePoints {β : ℝ} (hβ : 0 ≤ β) (h : spontMag ι β ≠ 0) :
    symState ι β ∉ Set.extremePoints NNReal (gibbsStates ι β) := fun hext => by
  have h1 : (plusState ι β : Measure (Config ι)) = symState ι β :=
    hext.2 (plusState_mem_extremePoints hβ).1 (minusState_mem_extremePoints hβ).1
      ⟨2⁻¹, 2⁻¹, by positivity, by positivity, half_add_half, rfl⟩
  have h2 := integral_spin_plusState (ι := ι) hβ 0
  rw [h1, integral_spin_symState hβ] at h2
  exact h h2.symm

/-- **Long-range order above the critical value.** Let `d ≥ 2` and let `β` be above the critical
value, and let `m > 0` be the spontaneous magnetisation. The symmetric state is a Gibbs measure,
invariant under all translations of the lattice and under turning over all spins, so its mean spin
is zero. Its two-point function is at least `m²` for every pair of sites, however far apart. It is
not an extreme point of the set of Gibbs measures. -/
theorem ising_long_range_order {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (h : criticalBeta (Fin d) < β) :
    0 < spontMag (Fin d) β ∧ symState (Fin d) β ∈ gibbsStates (Fin d) β ∧
      (∀ v, (symState (Fin d) β).map (translateConf v) = symState (Fin d) β) ∧
      (symState (Fin d) β).map (fun τ x => !τ x) = symState (Fin d) β ∧
      (∀ x y, spontMag (Fin d) β ^ 2 ≤ ∫ τ, spin (τ x) * spin (τ y) ∂(symState (Fin d) β)) ∧
      symState (Fin d) β ∉ Set.extremePoints NNReal (gibbsStates (Fin d) β) := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  have hβ : 0 ≤ β := le_trans (by positivity) ((criticalBeta_mem_Icc (ι := Fin d)).1.trans h.le)
  have hm := spontMag_pos_of_criticalBeta_lt h
  exact ⟨hm, ⟨inferInstance, isGibbsMeasure_symState hβ⟩, symState_map_translate hβ,
    symState_map_not hβ, fun x y => (spontMag_sq_le hβ x y).trans_eq
      (integral_spin_mul_symState hβ x y).symm, symState_notMem_extremePoints hβ hm.ne'⟩

/-- **A number.** For `d ≥ 2` and `β ≥ 7/10` the two-point function of the symmetric state is at
least `1/2500` for every pair of sites. -/
theorem one_div_le_integral_spin_mul_symState [Nontrivial ι] {β : ℝ} (hβ : 7 / 10 ≤ β)
    (x y : ι → ℤ) : 1 / 2500 ≤ ∫ τ, spin (τ x) * spin (τ y) ∂(symState ι β) := by
  have h0 : 0 ≤ β := by linarith
  have hm := spontMag_ge (ι := ι) hβ
  rw [integral_spin_mul_symState h0]
  refine le_trans ?_ (spontMag_sq_le h0 x y)
  nlinarith

end

end SKEFTHawking.IsingPlusState
