import Mathlib

/-!
# Averages of a real lattice tetrad and its metric

A lattice tetrad is a real matrix `e` with an internal row index and a coordinate column index. Its
composite metric is `eᵀ * e`. This module proves which averages of the two are positive and which
vanish by symmetry, for one random tetrad.

* If the metric is integrable, the trace of its mean is positive unless `e` vanishes almost surely
  (`trace_meanMetric_pos`). A nonzero mean metric with a zero mean tetrad therefore holds in every
  such even state and does not distinguish phases (`even_state_has_metric_without_tetrad`). One
  Gaussian site is an example (`gaussianSite_metric_without_tetrad`).
* In a state with the reflections and exchanges of the coordinate axes, the mean metric is a
  multiple of the identity (`meanMetric_eq_smul_one`). A nonzero traceless part therefore implies
  that this symmetry is broken (`traceless_meanMetric_eq_zero`). The converse fails: a constant
  tetrad `C • O` as below, with `C ≠ 0`, is a counterexample.
* An isotropic condensate `C • O` with `O` orthogonal has metric `C² • 1`, so its traceless part
  vanishes (`traceless_metric_isotropic`). For `C ≠ 0` its determinant does not vanish
  (`det_isotropic_ne_zero`), while the mean determinant is zero in every state with one coordinate
  reflection (`mean_det_eq_zero`).
* If the field is `√G • ψ` and the law of `ψ` does not depend on `G`, the tetrad susceptibility is
  proportional to `G` and the metric susceptibility to `G²` (`tetrad_susceptibility_eq`,
  `metric_susceptibility_eq`). This is the case for a weight `exp (-S₂ / G)` with a positive
  quadratic `S₂` that does not contain `G`. It can fail when another term of the action has no
  factor `1 / G`.

Scope: real tetrads in Euclidean signature. An expectation is a Lean integral, which is zero when
the function is not integrable.
-/

noncomputable section

namespace SKEFTHawking.VestigialOrderParameter

open MeasureTheory Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- Square matrices with an internal row index and a coordinate column index. -/
abbrev Tetrad (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The mean tetrad. -/
def meanTetrad (μ : Measure Ω) (e : Ω → Tetrad n) : Tetrad n :=
  fun a i => ∫ ω, e ω a i ∂μ

/-- The mean composite metric. -/
def meanMetric (μ : Measure Ω) (e : Ω → Tetrad n) : Tetrad n :=
  fun i j => ∫ ω, ((e ω)ᵀ * e ω) i j ∂μ

/-- The traceless part of a matrix. -/
def traceless (M : Tetrad n) : Tetrad n := M - (M.trace / n) • (1 : Tetrad n)

/-- The state is unchanged by the map `T`: every real function of the tetrad has the same mean
before and after it. -/
def InvariantUnder (μ : Measure Ω) (e : Ω → Tetrad n) (T : Tetrad n → Tetrad n) : Prop :=
  ∀ f : Tetrad n → ℝ, Measurable f → ∫ ω, f (T (e ω)) ∂μ = ∫ ω, f (e ω) ∂μ

theorem trace_metric (A : Tetrad n) : (Aᵀ * A).trace = ∑ i, ∑ a, A a i ^ 2 := by
  simp [Matrix.trace, Matrix.mul_apply, pow_two]

theorem trace_metric_nonneg (A : Tetrad n) : 0 ≤ (Aᵀ * A).trace := by
  rw [trace_metric]; positivity

theorem trace_metric_eq_zero_iff (A : Tetrad n) : (Aᵀ * A).trace = 0 ↔ A = 0 := by
  rw [trace_metric, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)]
  constructor
  · intro h
    ext a i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => by positivity)).1
      (h i (Finset.mem_univ i)) a (Finset.mem_univ a)
    simpa using this
  · rintro rfl i _
    simp

theorem trace_meanMetric (μ : Measure Ω) (e : Ω → Tetrad n)
    (h : ∀ i j, Integrable (fun ω => ((e ω)ᵀ * e ω) i j) μ) :
    (meanMetric μ e).trace = ∫ ω, ((e ω)ᵀ * e ω).trace ∂μ := by
  simp only [Matrix.trace, Matrix.diag, meanMetric]
  exact (integral_finsetSum _ fun i _ => h i i).symm

/-- **The trace of the mean metric is positive** if the metric is integrable and the tetrad does not
vanish almost surely. -/
theorem trace_meanMetric_pos (μ : Measure Ω) (e : Ω → Tetrad n)
    (h : ∀ i j, Integrable (fun ω => ((e ω)ᵀ * e ω) i j) μ) (hne : ¬ e =ᵐ[μ] 0) :
    0 < (meanMetric μ e).trace := by
  have hint : Integrable (fun ω => ((e ω)ᵀ * e ω).trace) μ := by
    simpa only [Matrix.trace, Matrix.diag] using integrable_finsetSum _ fun i _ => h i i
  rw [trace_meanMetric μ e h]
  refine lt_of_le_of_ne (integral_nonneg fun ω => trace_metric_nonneg _) fun h0 => hne ?_
  have := (integral_eq_zero_iff_of_nonneg (fun ω => trace_metric_nonneg (e ω)) hint).1 h0.symm
  filter_upwards [this] with ω hω
  exact (trace_metric_eq_zero_iff _).1 hω

/-- The mean tetrad vanishes in every state that is even in the tetrad. -/
theorem meanTetrad_eq_zero (μ : Measure Ω) (e : Ω → Tetrad n)
    (heven : InvariantUnder μ e fun A => -A) : meanTetrad μ e = 0 := by
  ext a i
  have := heven (fun A => A a i) (by fun_prop)
  simp only [Matrix.neg_apply, integral_neg] at this
  simp only [meanTetrad, Matrix.zero_apply]
  linarith

/-- **A nonzero mean metric with a zero mean tetrad does not distinguish phases.** Every even state
with an integrable metric has both properties, unless the tetrad vanishes almost surely. -/
theorem even_state_has_metric_without_tetrad (μ : Measure Ω) (e : Ω → Tetrad n)
    (h : ∀ i j, Integrable (fun ω => ((e ω)ᵀ * e ω) i j) μ) (hne : ¬ e =ᵐ[μ] 0)
    (heven : InvariantUnder μ e fun A => -A) :
    meanTetrad μ e = 0 ∧ meanMetric μ e ≠ 0 := by
  refine ⟨meanTetrad_eq_zero μ e heven, fun h0 => ?_⟩
  have := trace_meanMetric_pos μ e h hne
  simp [h0] at this

/-- Reflection of the coordinate axis `k`. -/
def reflectAxis (k : Fin n) (A : Tetrad n) : Tetrad n :=
  fun a i => if i = k then -A a i else A a i

/-- Exchange of the coordinate axes by a permutation. -/
def permuteAxes (σ : Equiv.Perm (Fin n)) (A : Tetrad n) : Tetrad n := fun a i => A a (σ i)

/-- The state has the symmetry of the hypercubic lattice in its coordinate index. -/
structure CubicSymmetric (μ : Measure Ω) (e : Ω → Tetrad n) : Prop where
  reflect : ∀ k, InvariantUnder μ e (reflectAxis k)
  permute : ∀ σ, InvariantUnder μ e (permuteAxes σ)

theorem measurable_metric (i j : Fin n) :
    Measurable fun A : Tetrad n => (Aᵀ * A) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  fun_prop

/-- **In a cubic symmetric state the mean metric is a multiple of the identity.** -/
theorem meanMetric_eq_smul_one (μ : Measure Ω) (e : Ω → Tetrad n) (hs : CubicSymmetric μ e) :
    meanMetric μ e = ((meanMetric μ e).trace / n) • (1 : Tetrad n) := by
  have hoff : ∀ i j, i ≠ j → meanMetric μ e i j = 0 := by
    intro i j hij
    have := hs.reflect i (fun A => (Aᵀ * A) i j) (measurable_metric i j)
    have hneg : ∀ A : Tetrad n,
        ((reflectAxis i A)ᵀ * reflectAxis i A) i j = -(Aᵀ * A) i j := by
      intro A
      simp [Matrix.mul_apply, reflectAxis, hij.symm]
    simp only [hneg, integral_neg] at this
    simp only [meanMetric]
    linarith
  have hdiag : ∀ i j, meanMetric μ e i i = meanMetric μ e j j := by
    intro i j
    have := hs.permute (Equiv.swap i j) (fun A => (Aᵀ * A) j j) (measurable_metric j j)
    have hsw : ∀ A : Tetrad n,
        ((permuteAxes (Equiv.swap i j) A)ᵀ * permuteAxes (Equiv.swap i j) A) j j
          = (Aᵀ * A) i i := by
      intro A
      simp [Matrix.mul_apply, permuteAxes]
    simp only [hsw] at this
    exact this
  ext i j
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := i.pos
    positivity
  rcases eq_or_ne i j with rfl | hij
  · have : (meanMetric μ e).trace = n * meanMetric μ e i i := by
      simp only [Matrix.trace, Matrix.diag]
      rw [Finset.sum_congr rfl fun k _ => hdiag k i]
      simp
    simp [this, hn]
  · simp [hoff i j hij, hij]

/-- **The traceless part of the mean metric vanishes in every cubic symmetric state.** A nonzero
value therefore implies that the state is not cubic symmetric. -/
theorem traceless_meanMetric_eq_zero (μ : Measure Ω) (e : Ω → Tetrad n)
    (hs : CubicSymmetric μ e) : traceless (meanMetric μ e) = 0 := by
  rw [traceless, sub_eq_zero]
  exact meanMetric_eq_smul_one μ e hs

/-- The metric of an isotropic condensate is a multiple of the identity. -/
theorem metric_isotropic (C : ℝ) (O : Tetrad n) (hO : Oᵀ * O = 1) :
    (C • O)ᵀ * (C • O) = C ^ 2 • (1 : Tetrad n) := by
  simp [Matrix.transpose_smul, smul_smul, hO, pow_two]

/-- **The traceless metric does not detect an isotropic condensate.** -/
theorem traceless_metric_isotropic (C : ℝ) (O : Tetrad n) (hO : Oᵀ * O = 1) :
    traceless ((C • O)ᵀ * (C • O)) = 0 := by
  rw [metric_isotropic C O hO, traceless]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · have : (n : ℝ) ≠ 0 := by positivity
    simp [Matrix.trace_smul, this]

/-- The determinant of an isotropic condensate `C • O` with `C ≠ 0` does not vanish. -/
theorem det_isotropic_ne_zero {C : ℝ} (hC : C ≠ 0) (O : Tetrad n) (hO : Oᵀ * O = 1) :
    (C • O).det ≠ 0 := by
  have hdet : O.det * O.det = 1 := by
    have := congrArg Matrix.det hO
    simpa [Matrix.det_mul] using this
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hC) fun h => by simp [h] at hdet

/-- **The mean determinant vanishes in every state with one coordinate reflection.** -/
theorem mean_det_eq_zero (μ : Measure Ω) (e : Ω → Tetrad n) (k : Fin n)
    (hk : InvariantUnder μ e (reflectAxis k)) : ∫ ω, (e ω).det ∂μ = 0 := by
  have hdet : ∀ A : Tetrad n, (reflectAxis k A).det = -A.det := by
    intro A
    have : reflectAxis k A = A.updateCol k ((-1 : ℝ) • fun a => A a k) := by
      ext a i
      by_cases h : i = k
      · subst h; simp [reflectAxis]
      · simp [reflectAxis, h]
    rw [this, Matrix.det_updateCol_smul]
    simp
  have hm : Measurable fun A : Tetrad n => A.det := by
    simp only [Matrix.det_apply]
    fun_prop
  have := hk (fun A => A.det) hm
  simp only [hdet, integral_neg] at this
  linarith

/-! ### Susceptibilities of a rescaled field -/

/-- The susceptibility `V (⟨m²⟩ - ⟨m⟩²)` of a non-negative order parameter. -/
def susceptibility (μ : Measure Ω) (V : ℝ) (m : Ω → ℝ) : ℝ :=
  V * (∫ ω, m ω ^ 2 ∂μ - (∫ ω, m ω ∂μ) ^ 2)

/-- The susceptibility of `c * m` is `c²` times that of `m`. -/
theorem susceptibility_scaling (μ : Measure Ω) (V c : ℝ) (m : Ω → ℝ) :
    susceptibility μ V (fun ω => c * m ω) = c ^ 2 * susceptibility μ V m := by
  simp only [susceptibility, mul_pow, integral_const_mul]
  ring

/-- The Euclidean norm of a matrix, as the order parameters use it. -/
def frob (A : Tetrad n) : ℝ := √(∑ a, ∑ i, A a i ^ 2)

theorem frob_smul {c : ℝ} (hc : 0 ≤ c) (A : Tetrad n) : frob (c • A) = c * frob A := by
  have : ∑ a, ∑ i, (c • A) a i ^ 2 = c ^ 2 * ∑ a, ∑ i, A a i ^ 2 := by
    simp [mul_pow, Finset.mul_sum]
  rw [frob, this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, frob]

variable {X : Type*} [Fintype X]

/-- The magnitude of the lattice average of the tetrad. -/
def tetradMagnitude (φ : X → Tetrad n) : ℝ := frob ((Fintype.card X : ℝ)⁻¹ • ∑ x, φ x)

/-- The magnitude of the lattice average of the metric. -/
def metricMagnitude (φ : X → Tetrad n) : ℝ :=
  frob ((Fintype.card X : ℝ)⁻¹ • ∑ x, (φ x)ᵀ * φ x)

theorem tetradMagnitude_sqrt_smul (G : ℝ) (ψ : X → Tetrad n) :
    tetradMagnitude (fun x => √G • ψ x) = √G * tetradMagnitude ψ := by
  rw [tetradMagnitude, ← Finset.smul_sum, smul_comm, frob_smul (Real.sqrt_nonneg G),
    tetradMagnitude]

theorem metricMagnitude_sqrt_smul {G : ℝ} (hG : 0 ≤ G) (ψ : X → Tetrad n) :
    metricMagnitude (fun x => √G • ψ x) = G * metricMagnitude ψ := by
  have : ∀ x, (√G • ψ x)ᵀ * (√G • ψ x) = G • ((ψ x)ᵀ * ψ x) := by
    intro x
    simp [Matrix.transpose_smul, smul_smul, Real.mul_self_sqrt hG]
  simp only [metricMagnitude, this, ← Finset.smul_sum]
  rw [smul_comm, frob_smul hG]

/-- The tetrad susceptibility of the field `√G • ψ` is `G` times that of `ψ`. -/
theorem tetrad_susceptibility_eq (μ : Measure Ω) (V : ℝ) {G : ℝ} (hG : 0 ≤ G)
    (ψ : Ω → X → Tetrad n) :
    susceptibility μ V (fun ω => tetradMagnitude fun x => √G • ψ ω x)
      = G * susceptibility μ V fun ω => tetradMagnitude (ψ ω) := by
  simp only [tetradMagnitude_sqrt_smul]
  rw [susceptibility_scaling, Real.sq_sqrt hG]

/-- The metric susceptibility of the field `√G • ψ` is `G²` times that of `ψ`. -/
theorem metric_susceptibility_eq (μ : Measure Ω) (V : ℝ) {G : ℝ} (hG : 0 ≤ G)
    (ψ : Ω → X → Tetrad n) :
    susceptibility μ V (fun ω => metricMagnitude fun x => √G • ψ ω x)
      = G ^ 2 * susceptibility μ V fun ω => metricMagnitude (ψ ω) := by
  simp only [metricMagnitude_sqrt_smul hG]
  exact susceptibility_scaling μ V G _

/-- **A field that `G` only rescales has no susceptibility peak.** If the field is `√G • ψ`,
the law of `ψ` does not depend on `G`, and both susceptibilities of `ψ` are positive, then both
increase strictly with `G`. -/
theorem susceptibility_strictMonoOn (μ : Measure Ω) (V : ℝ) (ψ : Ω → X → Tetrad n)
    (ht : 0 < susceptibility μ V fun ω => tetradMagnitude (ψ ω))
    (hg : 0 < susceptibility μ V fun ω => metricMagnitude (ψ ω)) :
    StrictMonoOn (fun G => susceptibility μ V fun ω => tetradMagnitude fun x => √G • ψ ω x)
        (Set.Ioi 0) ∧
      StrictMonoOn (fun G => susceptibility μ V fun ω => metricMagnitude fun x => √G • ψ ω x)
        (Set.Ioi 0) := by
  refine ⟨fun G₁ h₁ G₂ h₂ h => ?_, fun G₁ h₁ G₂ h₂ h => ?_⟩ <;>
    simp only [Set.mem_Ioi] at h₁ h₂
  · simp only [tetrad_susceptibility_eq μ V h₁.le, tetrad_susceptibility_eq μ V h₂.le]
    exact mul_lt_mul_of_pos_right h ht
  · simp only [metric_susceptibility_eq μ V h₁.le, metric_susceptibility_eq μ V h₂.le]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h h₁.le two_ne_zero) hg

/-! ### One Gaussian site -/

open ProbabilityTheory

/-- One site whose tetrad components are independent Gaussians of variance `v`. For `0 < v` this is
the weight `exp (-Tr (eᵀ * e) / (2 v))`. -/
def gaussianSite (n : ℕ) (v : NNReal) : Measure (Tetrad n) :=
  Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 v

theorem invariantUnder_of_measurePreserving {ν : Measure (Tetrad n)} {T : Tetrad n → Tetrad n}
    (hT : MeasurePreserving T ν ν) : InvariantUnder ν id T := by
  intro f hf
  have := integral_map (μ := ν) hT.measurable.aemeasurable (f := f)
    (by rw [hT.map_eq]; exact hf.aestronglyMeasurable)
  rw [hT.map_eq] at this
  simpa using this.symm

theorem measurePreserving_neg_gaussian (v : NNReal) :
    MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 v) (gaussianReal 0 v) :=
  ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := v)⟩

/-- One Gaussian site is even and cubic symmetric. -/
theorem gaussianSite_symmetric (n : ℕ) (v : NNReal) :
    InvariantUnder (gaussianSite n v) id (fun A => -A) ∧
      CubicSymmetric (gaussianSite n v) id := by
  refine ⟨invariantUnder_of_measurePreserving ?_, ⟨fun k => ?_, fun σ => ?_⟩⟩
  · exact measurePreserving_pi _ _ fun _ => measurePreserving_pi _ _ fun _ =>
      measurePreserving_neg_gaussian v
  · refine invariantUnder_of_measurePreserving ?_
    refine measurePreserving_pi _ _
      (f := fun (_ : Fin n) (x : Fin n → ℝ) (i : Fin n) => if i = k then -x i else x i) fun _ => ?_
    refine measurePreserving_pi _ _
      (f := fun (i : Fin n) (x : ℝ) => if i = k then -x else x) fun i => ?_
    by_cases h : i = k
    · simpa [h] using measurePreserving_neg_gaussian v
    · simp only [h, ite_false]
      exact MeasurePreserving.id (gaussianReal 0 v)
  · refine invariantUnder_of_measurePreserving ?_
    refine measurePreserving_pi _ _
      (f := fun (_ : Fin n) (x : Fin n → ℝ) (i : Fin n) => x (σ i)) fun _ => ?_
    have := measurePreserving_piCongrLeft (fun _ : Fin n => gaussianReal 0 v) σ.symm
    convert this using 1
    ext x i
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) σ.symm x (σ i)
    simpa using h.symm

theorem integrable_gaussianSite_mul (n : ℕ) (v : NNReal) (a i j : Fin n) :
    Integrable (fun A : Tetrad n => A a i * A a j) (gaussianSite n v) := by
  have hrow : ∀ k : Fin n, MemLp (fun x : Fin n → ℝ => x k) 2
      (Measure.pi fun _ : Fin n => gaussianReal 0 v) := fun k =>
    (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 v) k)
  have hcol : ∀ k : Fin n, MemLp (fun A : Tetrad n => A a k) 2 (gaussianSite n v) := fun k =>
    (hrow k).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 v) a)
  exact (hcol i).integrable_mul (hcol j)

/-- **One Gaussian site has a mean metric without a mean tetrad**, for every variance `0 < v` and
every size `0 < n`. -/
theorem gaussianSite_metric_without_tetrad {n : ℕ} (hn : 0 < n) {v : NNReal} (hv : v ≠ 0) :
    meanTetrad (gaussianSite n v) id = 0 ∧ meanMetric (gaussianSite n v) id ≠ 0 := by
  refine even_state_has_metric_without_tetrad _ _ (fun i j => ?_) (fun h0 => ?_)
    (gaussianSite_symmetric n v).1
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, id]
    exact integrable_finsetSum _ fun a _ => integrable_gaussianSite_mul n v a i j
  · have := nullSingletonClass_gaussianReal (μ := 0) hv
    have k : Fin n := ⟨0, hn⟩
    have hp : MeasurePreserving (fun A : Tetrad n => A k k) (gaussianSite n v) (gaussianReal 0 v) :=
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 v) k).comp
        (measurePreserving_eval (fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 v) k)
    have h1 : ∀ᵐ A ∂gaussianSite n v, A k k = 0 := by
      filter_upwards [h0] with A hA
      have : A = 0 := hA
      simp [this]
    have h2 : ∀ᵐ x ∂gaussianReal 0 v, x = 0 := by
      rw [← hp.map_eq]
      exact (ae_map_iff hp.measurable.aemeasurable (measurableSet_singleton 0)).2 h1
    have h3 : gaussianReal 0 v {0} = 0 := measure_singleton 0
    have h4 : gaussianReal 0 v {0}ᶜ = 0 := h2
    have h5 := measure_add_measure_compl (μ := gaussianReal 0 v) (measurableSet_singleton (0 : ℝ))
    rw [h3, h4, measure_univ] at h5
    simp at h5

end SKEFTHawking.VestigialOrderParameter
