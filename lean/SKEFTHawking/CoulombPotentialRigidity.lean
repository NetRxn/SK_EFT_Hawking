import SKEFTHawking.ExternalPotentialEnergy
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Topology
import Mathlib.MeasureTheory.VectorMeasure.Operations
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Coulomb potentials that differ by a constant on a set of positive measure

For finitely many nuclei with real charges put `v(r) = c - Σ_p Z_p / |r - R_p|`
(`coulombPotential`). If `v - w` is constant on a set of positive measure, the nuclear charge
measures `Σ_p Z_p δ_{R_p}` of `v` and `w` agree and the constant is `c_v - c_w`. The same holds if
only `Σ_i (v - w)(x_i)` is constant on a set of positive measure in the configuration space of
`N ≥ 1` electrons. No quantum mechanics enters.

## Derived here

* `eqOn_zero_of_analyticOnNhd_of_measure_ne_zero`: a real-analytic function on a connected open
  subset of a finite-dimensional space that vanishes on a set of positive measure vanishes
  identically. Near a point where it is not zero, its zeros on each ray are isolated, and polar
  coordinates show that the zero set is null.
* `coulombSum_eq_zero_of_measure_ne_zero`: a sum `Σ_R q_R / |x - R|` that is constant on a set of
  positive measure has no nonzero coefficient. It is analytic off its centres, the complement of a
  finite set in `ℝ³` is connected, and multiplying by `|x - A|` and letting `x → A` gives `q_A = 0`.
* `coulombPotential_rigidity`, `coulombPotential_sub_of_chargeMeasure_eq`,
  `coulombPotential_ae_eq_iff`: the statements for potentials.
* `sum_coulombPotential_rigidity`: the statement for `N` electrons. It follows from the case of one
  electron by fixing the positions of the others.

## Scope

Charges are real, of either sign, and centres may coincide: the nuclei are a finite set of pairs
`(R, Z)`, and two pairs with the same `R` add. For that reason the conclusion is about the charge
measure and not about the set of pairs: `{(R, 3)}` and `{(R, 1), (R, 2)}` have the same potential.

`docs/audits/2026-10-17-publication-substance-construction/D10_COULOMB_HOHENBERG_KOHN.md` has a
written proof. It bounds the zeros of an analytic function with Rolle's theorem, uses that the
`N`-fold product of the punctured space is connected, and reads off the constant at infinity. Here
rays from a nonzero point replace the first step, fixing all electrons but one replaces the second,
and the third is not needed.
-/

namespace SKEFTHawking.DFT
open MeasureTheory Set Filter Topology

section AnalyticZeros
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A set that meets almost every point of every ray from the origin in a null set is null. -/
lemma measure_eq_zero_of_rays {S : Set E} (hS : MeasurableSet S) (h0 : (0 : E) ∉ S)
    (h : ∀ v : E, volume {t : ℝ | 0 < t ∧ t • v ∈ S} = 0) : μ S = 0 := by
  set T : Set (Metric.sphere (0 : E) 1 × Ioi (0 : ℝ)) := {q | q.2.1 • q.1.1 ∈ S} with hT
  have hTm : MeasurableSet T := by
    have hc : Continuous fun q : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) => q.2.1 • q.1.1 := by
      fun_prop
    exact hc.measurable hS
  have hT0 : (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) T = 0 := by
    refine Measure.measure_prod_null_of_ae_null hTm (.of_forall fun v => ?_)
    refine (withDensity_absolutelyContinuous _ _) ?_
    rw [(MeasurableEmbedding.subtypeVal measurableSet_Ioi).comap_apply]
    refine measure_mono_null ?_ (h v.1)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t.2, ht⟩
  have h1 := (μ.measurePreserving_homeomorphUnitSphereProd).measure_preimage hTm.nullMeasurableSet
  rw [hT0, (MeasurableEmbedding.subtypeVal (measurableSet_singleton (0 : E)).compl).comap_apply]
    at h1
  refine measure_mono_null (fun x hx => ?_) h1
  have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
  refine ⟨⟨x, hx0⟩, ?_, rfl⟩
  have : ((homeomorphUnitSphereProd E).symm (homeomorphUnitSphereProd E ⟨x, hx0⟩)).1 = x := by
    rw [Homeomorph.symm_apply_apply]
  show _ • _ ∈ S
  have e : ((homeomorphUnitSphereProd E ⟨x, hx0⟩).2 : ℝ) •
      ((homeomorphUnitSphereProd E ⟨x, hx0⟩).1 : E) = x := this
  rw [e]
  exact hx

/-- An analytic function on a ball that does not vanish at the centre vanishes only on a null
set. -/
lemma measure_zeros_ball_eq_zero {f : E → F} {p : E} {r : ℝ}
    (hf : AnalyticOnNhd ℝ f (Metric.ball p r)) (hp : f p ≠ 0) :
    μ {x ∈ Metric.ball p r | f x = 0} = 0 := by
  have hm : MeasurableSet {x ∈ Metric.ball p r | f x = 0} := by
    have h := hf.continuousOn.isOpen_inter_preimage Metric.isOpen_ball
      (isClosed_singleton (x := (0 : F))).isOpen_compl
    have e : {x ∈ Metric.ball p r | f x = 0}
        = Metric.ball p r \ (Metric.ball p r ∩ f ⁻¹' {0}ᶜ) := by
      ext x; simp
    rw [e]
    exact Metric.isOpen_ball.measurableSet.diff h.measurableSet
  have hm' : MeasurableSet ((fun x => p + x) ⁻¹' {x ∈ Metric.ball p r | f x = 0}) :=
    (measurable_const_add p) hm
  rw [← measure_preimage_add μ p]
  refine measure_eq_zero_of_rays μ hm' (by simp [hp]) fun v => ?_
  by_cases hr : 0 < r
  swap
  · refine measure_mono_null (fun t ht => ?_) measure_empty
    exact hr (Metric.pos_of_mem_ball ht.2.1)
  let L : ℝ → E := fun t => p + t • v
  have hL : AnalyticOnNhd ℝ L univ := fun t _ => by
    simp only [L]; fun_prop
  have hU : IsPreconnected (L ⁻¹' Metric.ball p r) := by
    have hc : Convex ℝ (L ⁻¹' Metric.ball p r) := by
      have h := (convex_ball p r).affine_preimage (AffineMap.lineMap p (p + v) : ℝ →ᵃ[ℝ] E)
      convert h using 2
      ext t
      simp [L, AffineMap.lineMap_apply, add_comm]
    exact hc.isPreconnected
  have hUo : IsOpen (L ⁻¹' Metric.ball p r) :=
    Metric.isOpen_ball.preimage (by simp only [L]; fun_prop)
  have hg : AnalyticOnNhd ℝ (f ∘ L) (L ⁻¹' Metric.ball p r) := fun t ht =>
    (hf _ ht).comp (hL t (mem_univ t))
  rcases hg.eqOn_zero_or_eventually_ne_zero_of_preconnected hU with h | h
  · exact absurd (by simpa [L] using h (show (0 : ℝ) ∈ L ⁻¹' Metric.ball p r by simp [L, hr])) hp
  · have h' := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) hUo.measurableSet h
    rw [mem_ae_iff, Measure.restrict_apply' hUo.measurableSet] at h'
    refine measure_mono_null (fun t ht => ?_) h'
    exact ⟨fun hn => hn ht.2.2, ht.2.1⟩

/-- **Zeros of analytic functions are null.** A real-analytic function on a connected open subset of
a finite-dimensional space that vanishes on a set of positive measure vanishes identically. -/
theorem eqOn_zero_of_analyticOnNhd_of_measure_ne_zero {f : E → F} {U : Set E}
    (hf : AnalyticOnNhd ℝ f U) (hU : IsOpen U) (hUc : IsPreconnected U)
    (h : μ {x ∈ U | f x = 0} ≠ 0) : EqOn f 0 U := by
  by_contra hne
  refine h (measure_null_of_locally_null _ fun x hx => ?_)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx.1
  -- a point near `x` at which `f` does not vanish
  have hfreq : ∃ᶠ y in 𝓝 x, f y ≠ 0 := fun hev => hne <|
    hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hx.1
      (hev.mono fun y hy => not_not.1 hy)
  obtain ⟨p, hp, hpx⟩ := (hfreq.and_eventually (Metric.ball_mem_nhds x (half_pos hr))).exists
  have hsub : Metric.ball p (r / 2) ⊆ U := (Metric.ball_subset_ball' (by
    have := Metric.mem_ball.1 hpx; linarith)).trans hball
  refine ⟨_, ?_, measure_zeros_ball_eq_zero μ (hf.mono hsub) hp⟩
  have h1 : Metric.ball p (r / 2) ∈ 𝓝 x :=
    Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_comm]; exact hpx)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with y hy hy'
  exact ⟨hy, hy'.2⟩

end AnalyticZeros

section Rigidity

/-- The potential `v(r) = c - Σ_p Z_p / |r - R_p|` of finitely many nuclei plus a constant. At a
nucleus the term is `0` by Lean's convention for division. -/
noncomputable def coulombPotential (c : ℝ) (nuclei : Finset (Space 3 × ℝ)) (r : Space 3) : ℝ :=
  c + nuclearPotential nuclei r

/-- The total charge at each point. A point carrying several entries of `nuclei` gets their sum. -/
noncomputable def nuclearCharge (nuclei : Finset (Space 3 × ℝ)) : Space 3 →₀ ℝ :=
  ∑ p ∈ nuclei, Finsupp.single p.1 p.2

/-- The nuclear charge measure `Σ_p Z_p δ_{R_p}`. -/
noncomputable def chargeMeasure (nuclei : Finset (Space 3 × ℝ)) : SignedMeasure (Space 3) :=
  ∑ p ∈ nuclei, p.2 • (Measure.dirac p.1).toSignedMeasure

lemma chargeMeasure_singleton (nuclei : Finset (Space 3 × ℝ)) (R : Space 3) :
    chargeMeasure nuclei {R} = nuclearCharge nuclei R := by
  classical
  have h : ∀ s : Finset (Space 3 × ℝ),
      (∑ p ∈ s, p.2 • (Measure.dirac p.1).toSignedMeasure : SignedMeasure (Space 3)) {R}
        = (∑ p ∈ s, Finsupp.single p.1 p.2) R := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      rw [Finset.sum_insert hp, Finset.sum_insert hp, add_apply, ih, add_apply, smul_apply,
        Measure.toSignedMeasure_apply_measurable (measurableSet_singleton R), Finsupp.single_apply]
      congr 1
      by_cases hR : p.1 = R
      · simp [measureReal_def, hR]
      · simp [measureReal_def, hR, Ne.symm hR]
  exact h nuclei

lemma chargeMeasure_eq_sum (nuclei : Finset (Space 3 × ℝ)) :
    chargeMeasure nuclei
      = (nuclearCharge nuclei).sum fun R Z => Z • (Measure.dirac R).toSignedMeasure := by
  classical
  rw [nuclearCharge, ← Finsupp.sum_finsetSum_index (by simp) (fun _ _ _ => add_smul _ _ _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact (Finsupp.sum_single_index
    (h := fun R Z => Z • (Measure.dirac R).toSignedMeasure) (zero_smul _ _)).symm

/-- Two charge measures agree exactly when the total charges at every point agree. -/
lemma chargeMeasure_eq_iff {nuclei nuclei' : Finset (Space 3 × ℝ)} :
    chargeMeasure nuclei = chargeMeasure nuclei'
      ↔ nuclearCharge nuclei = nuclearCharge nuclei' := by
  refine ⟨fun h => Finsupp.ext fun R => ?_, fun h => ?_⟩
  · rw [← chargeMeasure_singleton, ← chargeMeasure_singleton, h]
  · rw [chargeMeasure_eq_sum, chargeMeasure_eq_sum, h]

lemma nuclearPotential_eq_sum (nuclei : Finset (Space 3 × ℝ)) (r : Space 3) :
    nuclearPotential nuclei r = -(nuclearCharge nuclei).sum fun R Z => Z / ‖r - R‖ := by
  classical
  rw [nuclearCharge, ← Finsupp.sum_finsetSum_index (by simp) (fun _ _ _ => add_div _ _ _),
    nuclearPotential]
  exact congrArg Neg.neg <| Finset.sum_congr rfl fun p _ => by
    rw [Finsupp.sum_single_index (zero_div _)]

/-- The potential depends on the nuclei only through the charge measure. -/
theorem coulombPotential_congr {nuclei nuclei' : Finset (Space 3 × ℝ)} (c : ℝ)
    (h : chargeMeasure nuclei = chargeMeasure nuclei') :
    coulombPotential c nuclei = coulombPotential c nuclei' := by
  funext r
  rw [coulombPotential, coulombPotential, nuclearPotential_eq_sum, nuclearPotential_eq_sum,
    chargeMeasure_eq_iff.1 h]

/-- The difference of two potentials is again a constant minus a finite Coulomb sum. -/
lemma coulombPotential_sub (c c' : ℝ) (nuclei nuclei' : Finset (Space 3 × ℝ)) (r : Space 3) :
    coulombPotential c nuclei r - coulombPotential c' nuclei' r
      = (c - c') - (nuclearCharge nuclei - nuclearCharge nuclei').sum fun R Z => Z / ‖r - R‖ := by
  classical
  rw [coulombPotential, coulombPotential, nuclearPotential_eq_sum, nuclearPotential_eq_sum,
    Finsupp.sum_sub_index fun _ _ _ => sub_div _ _ _]
  ring

/-- A finite Coulomb sum `Σ_R q_R / |x - R|` is real analytic away from its centres. -/
lemma analyticOnNhd_coulombSum (q : Space 3 →₀ ℝ) :
    AnalyticOnNhd ℝ (fun x => q.sum fun R Z => Z / ‖x - R‖) (q.support : Set (Space 3))ᶜ := by
  intro x hx
  unfold Finsupp.sum
  refine Finset.analyticAt_fun_sum _ fun R hR => ?_
  have hne : x - R ≠ 0 := sub_ne_zero.2 fun h => hx (h ▸ hR)
  have h1 : AnalyticAt ℝ (fun y : Space 3 => ‖y - R‖) x :=
    ((contDiffAt_id.sub contDiffAt_const).norm ℝ hne).analyticAt
  exact analyticAt_const.div h1 (norm_ne_zero_iff.2 hne)

/-- **Coefficients of a Coulomb sum.** If `Σ_R q_R / |x - R|` is constant on a set of positive
measure, all coefficients vanish, and so does the constant. -/
theorem coulombSum_eq_zero_of_measure_ne_zero {q : Space 3 →₀ ℝ} {K : ℝ}
    (h : volume {x : Space 3 | (q.sum fun R Z => Z / ‖x - R‖) = K} ≠ 0) : q = 0 ∧ K = 0 := by
  classical
  have hfin : (q.support : Set (Space 3)).Finite := q.support.finite_toSet
  have hzero : EqOn (fun x => (q.sum fun R Z => Z / ‖x - R‖) - K) 0
      (q.support : Set (Space 3))ᶜ := by
    refine eqOn_zero_of_analyticOnNhd_of_measure_ne_zero volume
      ((analyticOnNhd_coulombSum q).sub analyticOnNhd_const) hfin.isClosed.isOpen_compl
      (hfin.countable.isConnected_compl_of_one_lt_rank (by
        rw [← Module.finrank_eq_rank, Space.finrank_eq_dim]; norm_num)).isPreconnected ?_
    refine fun h0 => h ?_
    have hnull : volume (q.support : Set (Space 3)) = 0 := hfin.measure_zero _
    refine measure_mono_null (fun x hx => ?_) (measure_union_null h0 hnull)
    by_cases hxs : x ∈ (q.support : Set (Space 3))
    · exact Or.inr hxs
    · exact Or.inl ⟨hxs, sub_eq_zero.2 hx⟩
  have hq : q = 0 := by
    ext A
    by_contra hA
    have hAs : A ∈ q.support := Finsupp.mem_support_iff.2 hA
    set g : Space 3 → ℝ := fun x => ∑ R ∈ q.support.erase A, q R / ‖x - R‖
    have hg : ContinuousAt g A := by
      refine tendsto_finsetSum _ fun R hR => ?_
      have hne : A - R ≠ 0 := sub_ne_zero.2 (Finset.ne_of_mem_erase hR).symm
      exact (ContinuousAt.div continuousAt_const (by fun_prop) (norm_ne_zero_iff.2 hne))
    have hn : Tendsto (fun x : Space 3 => ‖x - A‖) (𝓝[≠] A) (𝓝 0) := by
      have : Continuous fun x : Space 3 => ‖x - A‖ := by fun_prop
      simpa using (this.tendsto A).mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun x => q A + ‖x - A‖ * (g x - K)) (𝓝[≠] A) (𝓝 (q A + 0 * (g A - K))) :=
      tendsto_const_nhds.add (hn.mul ((hg.tendsto.mono_left nhdsWithin_le_nhds).sub_const K))
    have h2 : (fun x => q A + ‖x - A‖ * (g x - K)) =ᶠ[𝓝[≠] A] fun _ => 0 := by
      have hU : ((q.support.erase A : Finset (Space 3)) : Set (Space 3))ᶜ ∈ 𝓝 A :=
        (Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with x hx hxA
      have hxs : x ∈ (q.support : Set (Space 3))ᶜ := fun hmem =>
        hx (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hxA, hmem⟩))
      have hz : (q.sum fun R Z => Z / ‖x - R‖) - K = 0 := hzero hxs
      rw [Finsupp.sum, ← Finset.add_sum_erase _ _ hAs] at hz
      have hr : ‖x - A‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hxA)
      have e : ‖x - A‖ * (q A / ‖x - A‖) = q A := mul_div_cancel₀ _ hr
      have : ‖x - A‖ * (q A / ‖x - A‖ + g x - K) = 0 := by rw [hz, mul_zero]
      linear_combination this - e
    have h3 := tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds
    exact hA (by simpa using h3)
  refine ⟨hq, ?_⟩
  subst hq
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero h
  simpa using hx.symm

/-- **Rigidity of Coulomb potentials.** If the difference of two potentials
`c - Σ_p Z_p / |r - R_p|` and `c' - Σ_p Z'_p / |r - R'_p|` equals a constant `K` on a set of
positive measure, then `K = c - c'` and the nuclear charge measures agree. -/
theorem coulombPotential_rigidity {c c' K : ℝ} {nuclei nuclei' : Finset (Space 3 × ℝ)}
    (h : volume {r | coulombPotential c nuclei r - coulombPotential c' nuclei' r = K} ≠ 0) :
    K = c - c' ∧ chargeMeasure nuclei = chargeMeasure nuclei' := by
  obtain ⟨hq, hK⟩ := coulombSum_eq_zero_of_measure_ne_zero
    (q := nuclearCharge nuclei - nuclearCharge nuclei') (K := c - c' - K) (by
      convert h using 3
      ext r
      rw [coulombPotential_sub]
      constructor <;> intro h <;> linarith)
  exact ⟨by linarith, chargeMeasure_eq_iff.2 (sub_eq_zero.1 hq)⟩

/-- Equal charge measures give a constant difference at every point. With
`coulombPotential_rigidity`, a difference that is constant on a set of positive measure is constant
everywhere. -/
theorem coulombPotential_sub_of_chargeMeasure_eq {nuclei nuclei' : Finset (Space 3 × ℝ)}
    (h : chargeMeasure nuclei = chargeMeasure nuclei') (c c' : ℝ) (r : Space 3) :
    coulombPotential c nuclei r - coulombPotential c' nuclei' r = c - c' := by
  rw [coulombPotential_congr c h, coulombPotential, coulombPotential]
  ring

/-- Coulomb potentials that agree almost everywhere have equal constants and charge measures. -/
theorem coulombPotential_ae_eq_iff {c c' : ℝ} {nuclei nuclei' : Finset (Space 3 × ℝ)} :
    coulombPotential c nuclei =ᵐ[volume] coulombPotential c' nuclei'
      ↔ c = c' ∧ chargeMeasure nuclei = chargeMeasure nuclei' := by
  refine ⟨fun h => ?_, fun ⟨hc, h⟩ => ?_⟩
  · have h1 : ∀ᵐ r, r ∈ {r | coulombPotential c nuclei r - coulombPotential c' nuclei' r = 0} :=
      h.mono fun r hr => sub_eq_zero.2 hr
    obtain ⟨h2, h3⟩ := coulombPotential_rigidity (c := c) (c' := c') (K := 0)
      (nuclei := nuclei) (nuclei' := nuclei') (fun h0 => by
        have := measure_union_null h0 (mem_ae_iff.1 h1)
        rw [show {r | coulombPotential c nuclei r - coulombPotential c' nuclei' r = 0} ∪
          {r | r ∈ {r | coulombPotential c nuclei r - coulombPotential c' nuclei' r = 0}}ᶜ = univ
          from union_compl_self _] at this
        exact (NeZero.ne (volume : Measure (Space 3))) (Measure.measure_univ_eq_zero.1 this))
    exact ⟨by linarith, h3⟩
  · subst hc
    rw [coulombPotential_congr c h]

end Rigidity

section ManyElectrons
variable {N : ℕ}

/-- The configuration with electron `i` at `y` and the others at the origin. -/
private noncomputable def placeElectron (i : Fin N) : Space 3 →ₗ[ℝ] Space (3 * N) where
  toFun y := ⟨fun k => if (k : ℕ) / 3 = i then y.val ⟨(k : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩
    else 0⟩
  map_add' x y := by
    ext k
    by_cases h : (k : ℕ) / 3 = i <;> simp [h]
  map_smul' c x := by
    ext k
    by_cases h : (k : ℕ) / 3 = i <;> simp [h]

private lemma electronPos_placeElectron (i j : Fin N) (y : Space 3) :
    electronPos (placeElectron i y) j = if j = i then y else 0 := by
  ext k
  have h1 : (3 * (j : ℕ) + (k : ℕ)) / 3 = j := by have := k.2; omega
  have h2 : (3 * (j : ℕ) + (k : ℕ)) % 3 = k := by have := k.2; omega
  have h3 : (⟨(3 * (j : ℕ) + (k : ℕ)) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = k := Fin.ext h2
  change (if (3 * (j : ℕ) + (k : ℕ)) / 3 = (i : ℕ) then
    y.val ⟨(3 * (j : ℕ) + (k : ℕ)) % 3, Nat.mod_lt _ (by norm_num)⟩ else 0) = _
  rw [h1, h3]
  by_cases h : j = i
  · simp [h]
  · simp [h, Fin.val_ne_of_ne h]

/-- **Rigidity for `N` electrons.** If `Σ_i (v(x_i) - w(x_i))` equals a constant `K` on a set of
positive measure in the configuration space of `N ≥ 1` electrons, then `K = N (c - c')` and the
nuclear charge measures agree. -/
theorem sum_coulombPotential_rigidity (hN : 0 < N) {c c' K : ℝ}
    {nuclei nuclei' : Finset (Space 3 × ℝ)}
    (h : volume {x : Space (3 * N) | ∑ i, (coulombPotential c nuclei (electronPos x i)
      - coulombPotential c' nuclei' (electronPos x i)) = K} ≠ 0) :
    K = N * (c - c') ∧ chargeMeasure nuclei = chargeMeasure nuclei' := by
  classical
  set u : Space 3 → ℝ := fun r =>
    coulombPotential c nuclei r - coulombPotential c' nuclei' r with hu
  have hum : Measurable u := ((measurable_nuclearPotential nuclei).const_add c).sub
    ((measurable_nuclearPotential nuclei').const_add c')
  have hS : MeasurableSet {x : Space (3 * N) | ∑ i, u (electronPos x i) = K} :=
    (Finset.measurable_sum _ fun i _ => hum.comp (electronPos_continuous i).measurable)
      (measurableSet_singleton K)
  have hc : chargeMeasure nuclei = chargeMeasure nuclei' := by
    by_contra hne
    let i : Fin N := ⟨0, hN⟩
    refine h (measure_eq_zero_iff_ae_notMem.2 ?_)
    refine ae_mem_of_ae_add_linearMap_mem (placeElectron i) (volume : Measure (Space 3)) volume
      hS.compl fun y => ?_
    have h0 : volume {r : Space 3 | u (electronPos y i + r)
        = K - ∑ j ∈ Finset.univ.erase i, u (electronPos y j)} = 0 := by
      by_contra hr
      refine hne (coulombPotential_rigidity (c := c) (c' := c')
        (K := K - ∑ j ∈ Finset.univ.erase i, u (electronPos y j)) ?_).2
      rwa [← measure_preimage_add volume (electronPos y i)]
    rw [← compl_compl {r : Space 3 | _}, ← mem_ae_iff] at h0
    filter_upwards [h0] with r hr
    intro hmem
    refine hr ?_
    have hpos : ∀ j, electronPos (y + placeElectron i r) j
        = electronPos y j + if j = i then r else 0 := fun j => by
      rw [electronPos_add, electronPos_placeElectron]
    have hsum : ∑ j, u (electronPos (y + placeElectron i r) j) = K := hmem
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hpos i, ite_eq_left rfl,
      Finset.sum_congr rfl fun j hj => by
        rw [hpos j, ite_eq_right (Finset.ne_of_mem_erase hj), add_zero]] at hsum
    show u _ = _
    linarith
  refine ⟨?_, hc⟩
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero h
  have hx' : ∑ i : Fin N, (coulombPotential c nuclei (electronPos x i)
      - coulombPotential c' nuclei' (electronPos x i)) = K := hx
  simp_rw [coulombPotential_sub_of_chargeMeasure_eq hc] at hx'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hx'
  exact hx'.symm

end ManyElectrons

end SKEFTHawking.DFT
