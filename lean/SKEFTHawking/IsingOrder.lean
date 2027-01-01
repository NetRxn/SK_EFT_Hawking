import SKEFTHawking.ClassicalIsingDecay
import SKEFTHawking.IsingContour

/-!
# Long range order in the Ising model at low temperature

The zero-field Ising model on `ℤᵈ`, `d ≥ 2`, in which each bond carries the weight `exp (β s s')`,
as in `ClassicalIsingDecay` (`weight_eq_prod`). Sites are functions `ι → ℤ` on a finite set `ι` of
directions.

* `isingSpec β` is the specification on `ℤᵈ`: in a finite region `Λ`, given the spins outside, the
  law has weight `exp (β ∑ s s')`, summed over the bonds with at least one end in `Λ`.
* `isingSpec_minus_le` (**Peierls' bound**): with plus spins outside a box, the spin at any site is
  minus with probability at most `z² / (3 (1 - z)²)`, where `z = 9 exp (-4 β) < 1`. The bound does
  not depend on the box, the site or the dimension.
* `magnetisation_plus_ge`, `magnetisation_gap`: for `β ≥ 7/10` the mean spin is at least `1/50` with
  plus spins outside the box and at most `-1/50` with minus spins. For `β ≥ 1` it is at least
  `73/75` (`magnetisation_plus_ge_of_one_le`).
* `exists_isGibbsMeasure_limit`: for every `β` and every boundary condition the finite-volume laws
  have a limit point, and it is a Gibbs measure for `isingSpec β`.
* `ising_not_unique`: for `d ≥ 2` and `β ≥ 7/10` there are two Gibbs measures, with mean spin at
  least `1/50` at every site and at most `-1/50` at every site.

The argument is that of Peierls (Proc. Cambridge Philos. Soc. 32 (1936) 477), made rigorous by
Griffiths (Phys. Rev. 136 (1964) A437) and Dobrushin (Theory Probab. Appl. 10 (1965) 193). No
novelty is claimed. The value `7/10` comes from the crude count of contours and is not the critical
value: in dimension two that is `log (1 + √2) / 2`, about `0.44`. Nothing is claimed about the
decay of correlations, translation invariance or the number of extremal Gibbs measures. Convergence
of the full sequence of cubes and extremality of the two measures are not claimed.
-/

namespace SKEFTHawking.IsingOrder

open Finset MeasureTheory IsingContour
open ClassicalIsing (spin)
open MarkovSemigroups (GibbsSpec IsGibbsMeasure SpinConfig)
open scoped BoundedContinuousFunction Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The specification -/

/-- Spin configurations on `ℤᵈ`; `true` is plus. -/
abbrev Config (ι : Type*) := SpinConfig (ι → ℤ) Bool

/-- The configuration equal to `ξ` in `Λ` and to `η` outside. -/
def glue (Λ : Finset (ι → ℤ)) (ξ : Λ → Bool) (η : Config ι) : Config ι :=
  fun x => if h : x ∈ Λ then ξ ⟨x, h⟩ else η x

omit [DecidableEq ι] in
/-- Inside `Λ` the glued configuration is `ξ`. -/
theorem glue_mem {Λ : Finset (ι → ℤ)} (ξ : Λ → Bool) (η : Config ι) {x : ι → ℤ} (h : x ∈ Λ) :
    glue Λ ξ η x = ξ ⟨x, h⟩ := dite_eq_left h

omit [DecidableEq ι] in
/-- Outside `Λ` the glued configuration is `η`. -/
theorem glue_notMem {Λ : Finset (ι → ℤ)} (ξ : Λ → Bool) (η : Config ι) {x : ι → ℤ} (h : x ∉ Λ) :
    glue Λ ξ η x = η x := dite_eq_right h

/-- The sum of `s s'` over the bonds with at least one end in `Λ`. -/
def bondSum (Λ : Finset (ι → ℤ)) (τ : Config ι) : ℝ :=
  ∑ b ∈ touching Λ, spin (τ b.1) * spin (τ (shift b.1 b.2 1))

/-- The Boltzmann weight of a configuration in the region `Λ`. -/
def weight (β : ℝ) (Λ : Finset (ι → ℤ)) (τ : Config ι) : ℝ := Real.exp (β * bondSum Λ τ)

/-- The partition function in `Λ` with boundary condition `η`. -/
def partition (β : ℝ) (Λ : Finset (ι → ℤ)) (η : Config ι) : ℝ :=
  ∑ ξ : Λ → Bool, weight β Λ (glue Λ ξ η)

/-- The mean of `f` in `Λ` with boundary condition `η`. -/
def mean (β : ℝ) (Λ : Finset (ι → ℤ)) (f : Config ι → ℝ) (η : Config ι) : ℝ :=
  (∑ ξ : Λ → Bool, weight β Λ (glue Λ ξ η) * f (glue Λ ξ η)) / partition β Λ η

/-- The finite-volume law in `Λ` with boundary condition `η`. -/
def boxLaw (β : ℝ) (Λ : Finset (ι → ℤ)) (η : Config ι) : Measure (Config ι) :=
  ∑ ξ : Λ → Bool, ENNReal.ofReal (weight β Λ (glue Λ ξ η) / partition β Λ η) •
    Measure.dirac (glue Λ ξ η)

/-- Weights are positive. -/
theorem weight_pos (β : ℝ) (Λ : Finset (ι → ℤ)) (τ : Config ι) : 0 < weight β Λ τ :=
  Real.exp_pos _

/-- The weight is the product of the pair weights `ClassicalIsing.isingWeight β` over the bonds at
`Λ`, each bond taken in both orders. This is the convention of `ClassicalIsing.isingMeasure`. -/
theorem weight_eq_prod (β : ℝ) (Λ : Finset (ι → ℤ)) (τ : Config ι) :
    weight β Λ τ = ∏ b ∈ touching Λ,
      (ClassicalIsing.isingWeight β).w (τ b.1) (τ (shift b.1 b.2 1)) *
        (ClassicalIsing.isingWeight β).w (τ (shift b.1 b.2 1)) (τ b.1) := by
  rw [weight, bondSum, mul_sum, Real.exp_sum]
  refine prod_congr rfl fun b _ => ?_
  simp only [ClassicalIsing.isingWeight]
  rw [← Real.exp_add]
  congr 1
  ring

/-- The partition function is positive. -/
theorem partition_pos (β : ℝ) (Λ : Finset (ι → ℤ)) (η : Config ι) : 0 < partition β Λ η :=
  sum_pos (fun _ _ => weight_pos _ _ _) univ_nonempty

instance (β : ℝ) (Λ : Finset (ι → ℤ)) (η : Config ι) : IsProbabilityMeasure (boxLaw β Λ η) := by
  constructor
  rw [boxLaw, _root_.sum_apply]
  simp only [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg
    fun _ _ => div_nonneg (weight_pos _ _ _).le (partition_pos _ _ _).le, ← sum_div]
  exact (congrArg _ (div_self (partition_pos β Λ η).ne')).trans ENNReal.ofReal_one

/-- Integrals over the finite-volume law are normalised Boltzmann sums. -/
theorem integral_boxLaw (β : ℝ) (Λ : Finset (ι → ℤ)) (η : Config ι) (f : Config ι → ℝ) :
    ∫ τ, f τ ∂(boxLaw β Λ η) = mean β Λ f η := by
  rw [boxLaw, integral_finsetSum_measure fun ξ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, mean, sum_div]
  refine sum_congr rfl fun ξ _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
    (div_nonneg (weight_pos _ _ _).le (partition_pos _ _ _).le), smul_eq_mul, div_mul_eq_mul_div]

/-- Probabilities of the finite-volume law are means of indicators. -/
theorem toReal_boxLaw (β : ℝ) (Λ : Finset (ι → ℤ)) (η : Config ι) {A : Set (Config ι)}
    (hA : MeasurableSet A) : (boxLaw β Λ η A).toReal = mean β Λ (A.indicator 1) η := by
  rw [← integral_boxLaw, integral_indicator_one hA]; rfl

omit [DecidableEq ι] in
/-- Gluing uses only the spins of the boundary condition outside `Λ`. -/
theorem glue_congr (Λ : Finset (ι → ℤ)) (ξ : Λ → Bool) {σ τ : Config ι}
    (h : ∀ x, x ∉ Λ → σ x = τ x) : glue Λ ξ σ = glue Λ ξ τ := by
  funext x
  by_cases hx : x ∈ Λ
  · rw [glue_mem _ _ hx, glue_mem _ _ hx]
  · rw [glue_notMem _ _ hx, glue_notMem _ _ hx, h x hx]

omit [DecidableEq ι] in
/-- The glued configuration depends continuously on the boundary condition. -/
theorem continuous_glue (Λ : Finset (ι → ℤ)) (ξ : Λ → Bool) : Continuous (glue Λ ξ) := by
  refine continuous_pi fun x => ?_
  by_cases hx : x ∈ Λ
  · simpa only [glue_mem _ _ hx] using continuous_const
  · simpa only [glue_notMem _ _ hx] using continuous_apply x

omit [Fintype ι] [DecidableEq ι] in
/-- The spin at a site is a continuous function of the configuration. -/
theorem continuous_spin (x : ι → ℤ) : Continuous fun τ : Config ι => spin (τ x) :=
  (continuous_of_discreteTopology (f := spin)).comp (continuous_apply x)

/-- The weight is continuous. -/
theorem continuous_weight (β : ℝ) (Λ : Finset (ι → ℤ)) : Continuous (weight β Λ) :=
  Real.continuous_exp.comp (continuous_const.mul
    (continuous_finsetSum _ fun _ _ => (continuous_spin _).mul (continuous_spin _)))

/-- The partition function is continuous in the boundary condition. -/
theorem continuous_partition (β : ℝ) (Λ : Finset (ι → ℤ)) : Continuous (partition β Λ) :=
  continuous_finsetSum _ fun ξ _ => (continuous_weight β Λ).comp (continuous_glue Λ ξ)

/-- The mean of a continuous function is continuous in the boundary condition. -/
theorem continuous_mean (β : ℝ) (Λ : Finset (ι → ℤ)) {f : Config ι → ℝ} (hf : Continuous f) :
    Continuous (mean β Λ f) :=
  (continuous_finsetSum _ fun ξ _ => ((continuous_weight β Λ).comp (continuous_glue Λ ξ)).mul
    (hf.comp (continuous_glue Λ ξ))).div (continuous_partition β Λ)
      fun η => (partition_pos β Λ η).ne'

/-- The mean of a measurable function is measurable in the boundary condition. -/
theorem measurable_mean (β : ℝ) (Λ : Finset (ι → ℤ)) {f : Config ι → ℝ} (hf : Measurable f) :
    Measurable (mean β Λ f) :=
  (Finset.measurable_sum _ fun ξ _ =>
    ((continuous_weight β Λ).comp (continuous_glue Λ ξ)).measurable.mul
      (hf.comp (continuous_glue Λ ξ).measurable)).div (continuous_partition β Λ).measurable

/-- **The Ising specification on `ℤᵈ`**, without external field and with weight `exp (β s s')` for
each bond. -/
def isingSpec (ι : Type*) [Fintype ι] [DecidableEq ι] (β : ℝ) : GibbsSpec (ι → ℤ) Bool where
  condDist := boxLaw β
  isProb _ _ := inferInstance
  consistent Λ σ τ h := by
    unfold boxLaw partition
    simp only [glue_congr Λ _ h]
  proper Λ σ := by
    rw [← measure_univ (μ := boxLaw β Λ σ), boxLaw, _root_.sum_apply, _root_.sum_apply]
    refine sum_congr rfl fun ξ _ => ?_
    rw [_root_.smul_apply, _root_.smul_apply, measure_univ,
      Measure.dirac_apply_of_mem fun x hx => glue_notMem ξ σ hx]
  measurable_condDist Λ A hA := by
    simp only [toReal_boxLaw β Λ _ hA]
    exact measurable_mean β Λ (measurable_one.indicator hA)

/-- The conditional distributions of `isingSpec` are the finite-volume laws. -/
theorem isingSpec_condDist (β : ℝ) (Λ : Finset (ι → ℤ)) (η : Config ι) :
    (isingSpec ι β).condDist Λ η = boxLaw β Λ η := rfl

/-! ### Nested regions -/

/-- Changing the spins in `Λ` changes the sum over the bonds at `Δ ⊇ Λ` and the sum over the bonds
at `Λ` by the same amount. -/
theorem bondSum_add_bondSum {Λ Δ : Finset (ι → ℤ)} (h : Λ ⊆ Δ) {σ τ : Config ι}
    (hστ : ∀ x, x ∉ Λ → σ x = τ x) :
    bondSum Δ σ + bondSum Λ τ = bondSum Δ τ + bondSum Λ σ := by
  have hsub : touching Λ ⊆ touching Δ := fun b hb =>
    mem_touching.2 ((mem_touching.1 hb).imp (fun h' => h h') fun h' => h h')
  have h1 : ∑ b ∈ touching Δ \ touching Λ, spin (σ b.1) * spin (σ (shift b.1 b.2 1)) =
      ∑ b ∈ touching Δ \ touching Λ, spin (τ b.1) * spin (τ (shift b.1 b.2 1)) := by
    refine sum_congr rfl fun b hb => ?_
    have hb' := (mem_sdiff.1 hb).2
    rw [mem_touching, not_or] at hb'
    rw [hστ _ hb'.1, hστ _ hb'.2]
  unfold bondSum
  rw [← sum_sdiff hsub, ← sum_sdiff hsub, h1]
  ring

/-- Replace the spins of `ξ` in `Λ` by those of `ζ`. -/
private def patch {Λ Δ : Finset (ι → ℤ)} (ξ : Δ → Bool) (ζ : Λ → Bool) : Δ → Bool :=
  fun x => if h : x.1 ∈ Λ then ζ ⟨x.1, h⟩ else ξ x

omit [DecidableEq ι] in
private theorem glue_glue {Λ Δ : Finset (ι → ℤ)} (h : Λ ⊆ Δ) (ξ : Δ → Bool) (ζ : Λ → Bool)
    (η : Config ι) : glue Λ ζ (glue Δ ξ η) = glue Δ (patch ξ ζ) η := by
  funext x
  by_cases hx : x ∈ Λ
  · rw [glue_mem _ _ hx, glue_mem _ _ (h hx), patch, dite_eq_left hx]
  · rw [glue_notMem _ _ hx]
    by_cases hx' : x ∈ Δ
    · rw [glue_mem _ _ hx', glue_mem _ _ hx', patch, dite_eq_right hx]
    · rw [glue_notMem _ _ hx', glue_notMem _ _ hx']

/-- **Consistency for nested regions.** Averaging first in `Λ` and then in `Δ ⊇ Λ` is the same as
averaging in `Δ`. -/
theorem mean_mean (β : ℝ) {Λ Δ : Finset (ι → ℤ)} (h : Λ ⊆ Δ) (f : Config ι → ℝ) (η : Config ι) :
    mean β Δ (mean β Λ f) η = mean β Δ f η := by
  rw [mean, mean]
  congr 1
  let swap : (Δ → Bool) × (Λ → Bool) → (Δ → Bool) × (Λ → Bool) :=
    fun p => (patch p.1 p.2, fun x => p.1 ⟨x.1, h x.2⟩)
  have hswap : Function.Involutive swap := by
    rintro ⟨ξ, ζ⟩
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · by_cases hx : x.1 ∈ Λ <;> simp [swap, patch, hx]
    · simp [swap, patch]
  let G : (Δ → Bool) × (Λ → Bool) → ℝ := fun p =>
    weight β Δ (glue Δ p.1 η) * f (glue Δ p.1 η) *
      (weight β Λ (glue Λ p.2 (glue Δ p.1 η)) / partition β Λ (glue Δ p.1 η))
  have hG : ∀ ξ : Δ → Bool, ∑ ζ : Λ → Bool, G (ξ, ζ) =
      weight β Δ (glue Δ ξ η) * f (glue Δ ξ η) := fun ξ => by
    simp only [G]
    rw [← mul_sum, ← sum_div]
    exact (congrArg _ (div_self (partition_pos β Λ _).ne')).trans (mul_one _)
  rw [← sum_congr rfl fun ξ _ => hG ξ, ← Fintype.sum_prod_type, ← Equiv.sum_comp hswap.toPerm,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun ξ _ => ?_
  rw [mean, mul_div_assoc', mul_sum, sum_div]
  refine sum_congr rfl fun ζ _ => ?_
  have hoff : ∀ x, x ∉ Λ → glue Δ ξ η x = glue Δ (patch ξ ζ) η x := fun x hx => by
    rw [← glue_glue h, glue_notMem _ _ hx]
  have hback : glue Λ (fun x => ξ ⟨x.1, h x.2⟩) (glue Δ (patch ξ ζ) η) = glue Δ ξ η := by
    funext x
    by_cases hx : x ∈ Λ
    · rw [glue_mem _ _ hx, glue_mem _ _ (h hx)]
    · rw [glue_notMem _ _ hx, hoff x hx]
  have hZ : partition β Λ (glue Δ ξ η) = partition β Λ (glue Δ (patch ξ ζ) η) := by
    unfold partition
    simp only [glue_congr Λ _ hoff]
  have hw : weight β Δ (glue Δ ξ η) * weight β Λ (glue Δ (patch ξ ζ) η) =
      weight β Δ (glue Δ (patch ξ ζ) η) * weight β Λ (glue Δ ξ η) := by
    simp only [weight]
    rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add, bondSum_add_bondSum h hoff]
  change _ = G (patch ξ ζ, fun x => ξ ⟨x.1, h x.2⟩)
  simp only [G]
  rw [hback, glue_glue h, hZ, ← mul_assoc, hw]
  ring

/-! ### Turning over the interior of a contour -/

/-- Turn over the spins in `S`. -/
private def turn (S : Finset (ι → ℤ)) (τ : Config ι) : Config ι :=
  fun x => if x ∈ S then !τ x else τ x

private theorem spin_not (b : Bool) : spin (!b) = -spin b := by cases b <;> simp [spin]

private theorem spin_mul_of_ne {b c : Bool} (h : b ≠ c) : spin b * spin c = -1 := by
  cases b <;> cases c <;> simp_all [spin]

/-- If all bonds of a contour `K` join unequal spins, turning over its interior raises the sum over
the bonds by `2 |K|`. -/
private theorem bondSum_turn {Λ S : Finset (ι → ℤ)} {K : Finset (Bond ι)} (h : IsInterior S K)
    (hK : K ⊆ touching Λ) {τ : Config ι} (hτ : ∀ b ∈ K, τ b.1 ≠ τ (shift b.1 b.2 1)) :
    bondSum Λ (turn S τ) = bondSum Λ τ + 2 * K.card := by
  have h1 : (2 * K.card : ℝ) = ∑ b ∈ touching Λ, if b ∈ K then 2 else 0 := by
    rw [sum_ite_mem, inter_eq_right.2 hK, sum_const, nsmul_eq_mul, mul_comm]
  rw [bondSum, bondSum, h1, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  have hb := h b.1 b.2
  by_cases hbK : b ∈ K
  · have h2 := spin_mul_of_ne (hτ b hbK)
    rw [ite_eq_left hbK]
    by_cases hx : b.1 ∈ S <;> by_cases hy : shift b.1 b.2 1 ∈ S
    · exact absurd (iff_of_true hx hy) (hb.1 hbK)
    · simp only [turn, hx, hy, ite_true, ite_false, spin_not]; linarith
    · simp only [turn, hx, hy, ite_true, ite_false, spin_not]; linarith
    · exact absurd (iff_of_false hx hy) (hb.1 hbK)
  · rw [ite_eq_right hbK, add_zero]
    by_cases hx : b.1 ∈ S <;> by_cases hy : shift b.1 b.2 1 ∈ S
    · simp only [turn, hx, hy, ite_true, spin_not]; ring
    · exact absurd (hb.2 fun h => hy (h.1 hx)) hbK
    · exact absurd (hb.2 fun h => hx (h.2 hy)) hbK
    · simp only [turn, hx, hy, ite_false]

/-- **Cost of a contour.** If the interior of `K` lies in `Λ`, all bonds of `K` join unequal spins
with probability at most `exp (-2 β |K|)`, for every boundary condition and every real `β`. -/
theorem mean_contour_le (β : ℝ) {Λ S : Finset (ι → ℤ)} {K : Finset (Bond ι)}
    (h : IsInterior S K) (hS : S ⊆ Λ) (η : Config ι) :
    mean β Λ (fun τ => if ∀ b ∈ K, τ b.1 ≠ τ (shift b.1 b.2 1) then 1 else 0) η ≤
      Real.exp (-(2 * β)) ^ K.card := by
  have hK := h.subset_touching hS
  let φ : (Λ → Bool) → Λ → Bool := fun ξ x => if x.1 ∈ S then !ξ x else ξ x
  have hφ : Function.Involutive φ := fun ξ => funext fun x => by
    by_cases hx : x.1 ∈ S <;> simp [φ, hx]
  have hglue (ξ : Λ → Bool) : glue Λ (φ ξ) η = turn S (glue Λ ξ η) := funext fun x => by
    by_cases hx : x ∈ Λ
    · simp only [glue_mem _ _ hx, turn, φ]
    · simp only [glue_notMem _ _ hx, turn, ite_eq_right fun hxS => hx (hS hxS)]
  rw [mean, div_le_iff₀ (partition_pos β Λ η)]
  calc _ ≤ ∑ ξ : Λ → Bool, Real.exp (-(2 * β)) ^ K.card * weight β Λ (glue Λ (φ ξ) η) := by
        refine sum_le_sum fun ξ _ => ?_
        split_ifs with hξ
        · rw [hglue, weight, weight, bondSum_turn h hK hξ, ← Real.exp_natCast_mul, ← Real.exp_add,
            mul_one]
          exact Real.exp_le_exp.2 (by ring_nf; exact le_rfl)
        · rw [mul_zero]
          exact mul_nonneg (by positivity) (weight_pos _ _ _).le
    _ = _ := by
        rw [← mul_sum, partition]
        exact congrArg _ (Equiv.sum_comp hφ.toPerm fun ξ => weight β Λ (glue Λ ξ η))

/-! ### Peierls' bound -/

open Classical in
/-- The contours at `Λ` around `x`. -/
private def contours (Λ : Finset (ι → ℤ)) (x : ι → ℤ) : Finset (Finset (Bond ι)) :=
  (touching Λ).powerset.filter fun K => MinEven K ∧ ∃ S, IsInterior S K ∧ x ∈ S

private theorem mem_contours {Λ : Finset (ι → ℤ)} {x : ι → ℤ} {K : Finset (Bond ι)} :
    K ∈ contours Λ x ↔ K ⊆ touching Λ ∧ MinEven K ∧ ∃ S, IsInterior S K ∧ x ∈ S := by
  simp only [contours, mem_filter, mem_powerset]

/-- With plus spins outside `Λ`, a minus spin lies inside a contour of unequal bonds. -/
private theorem exists_contour [Nontrivial ι] {Λ : Finset (ι → ℤ)} (ξ : Λ → Bool) {x : ι → ℤ}
    (hx : glue Λ ξ (fun _ => true) x = false) : ∃ K ∈ contours Λ x, ∀ b ∈ K,
      glue Λ ξ (fun _ => true) b.1 ≠ glue Λ ξ (fun _ => true) (shift b.1 b.2 1) := by
  set τ := glue Λ ξ fun _ => true with hτ
  have hoff : ∀ y, τ y = false → y ∈ Λ := fun y hy => by
    by_contra hyΛ
    rw [hτ, glue_notMem _ _ hyΛ] at hy
    exact Bool.noConfusion hy
  have hM (y : ι → ℤ) : y ∈ Λ.filter (fun y => τ y = false) ↔ τ y = false := by
    rw [mem_filter, and_iff_right_iff_imp]; exact hoff y
  have hI : IsInterior (Λ.filter fun y => τ y = false)
      ((touching Λ).filter fun b => τ b.1 ≠ τ (shift b.1 b.2 1)) := by
    intro y i
    rw [mem_filter, mem_touching, hM, hM]
    have h1 := hoff y
    have h2 := hoff (shift y i 1)
    revert h1 h2
    cases τ y <;> cases τ (shift y i 1) <;> simp <;> tauto
  obtain ⟨K, hK, hmin, hS⟩ := hI.exists_minEven ((hM x).2 hx)
  exact ⟨K, mem_contours.2 ⟨fun b hb => (mem_filter.1 (hK hb)).1, hmin, hS⟩,
    fun b hb => (mem_filter.1 (hK hb)).2⟩

/-- The number `z² / (3 (1 - z)²)` with `z = 9 exp (-4 β)`, which is the sum, for `z < 1`, of
`(k - 1) 3 ^ (2 k - 1) exp (-4 β k)` over `k ≥ 2`. -/
def peierlsBound (β : ℝ) : ℝ :=
  (9 * Real.exp (-(4 * β))) ^ 2 / (3 * (1 - 9 * Real.exp (-(4 * β))) ^ 2)

private theorem hasSum_peierls {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) :
    HasSum (fun k : ℕ => ((k - 1 : ℕ) : ℝ) * z ^ k / 3) (z ^ 2 / (3 * (1 - z) ^ 2)) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one
    (by rwa [Real.norm_of_nonneg h0] : ‖z‖ < 1)).mul_left (z / 3)
  have h2 : HasSum (fun k : ℕ => ((k + 1 - 1 : ℕ) : ℝ) * z ^ (k + 1) / 3)
      (z / 3 * (z / (1 - z) ^ 2)) := by
    have he : (fun k : ℕ => ((k + 1 - 1 : ℕ) : ℝ) * z ^ (k + 1) / 3) =
        fun k : ℕ => z / 3 * ((k : ℝ) * z ^ k) := funext fun k => by
      rw [Nat.add_sub_cancel]
      ring
    rw [he]
    exact h
  have h3 := (hasSum_nat_add_iff (f := fun k : ℕ => ((k - 1 : ℕ) : ℝ) * z ^ k / 3) 1).1 h2
  have h4 : z ^ 2 / (3 * (1 - z) ^ 2) = z / 3 * (z / (1 - z) ^ 2) +
      ∑ k ∈ range 1, ((k - 1 : ℕ) : ℝ) * z ^ k / 3 := by
    rw [sum_range_one, Nat.zero_sub, Nat.cast_zero, zero_mul, zero_div, add_zero,
      div_mul_div_comm, ← pow_two]
  rw [h4]
  exact h3

private theorem sum_contours_le [Nontrivial ι] {β : ℝ} (hβ : 9 * Real.exp (-(4 * β)) < 1)
    (Λ : Finset (ι → ℤ)) (x : ι → ℤ) :
    ∑ K ∈ contours Λ x, Real.exp (-(2 * β)) ^ K.card ≤ peierlsBound β := by
  set z := 9 * Real.exp (-(4 * β)) with hz
  have hz0 : 0 ≤ z := by positivity
  have hu : Real.exp (-(4 * β)) = Real.exp (-(2 * β)) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hmaps : ∀ K ∈ contours Λ x, K.card / 2 ∈ range ((touching Λ).card + 1) := fun K hK =>
    mem_range.2 (Nat.lt_succ_iff.2 ((Nat.div_le_self _ _).trans
      (card_le_card (mem_contours.1 hK).1)))
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine (sum_le_sum fun k _ => ?_).trans
    (sum_le_hasSum (range ((touching Λ).card + 1)) (fun k _ => by positivity)
      (hasSum_peierls hz0 hβ))
  have hcard : ∀ K ∈ (contours Λ x).filter (fun K => K.card / 2 = k), K.card = 2 * k :=
    fun K hK => by
      obtain ⟨hK, hk⟩ := mem_filter.1 hK
      obtain ⟨-, -, S, hS, -⟩ := mem_contours.1 hK
      rw [← hk, Nat.two_mul_div_two_of_even hS.even_card]
  rw [sum_congr rfl fun K hK => by rw [hcard K hK], sum_const, nsmul_eq_mul]
  have hcount := card_minEven_interior_le x (m := 2 * k)
    ((contours Λ x).filter fun K => K.card / 2 = k) fun K hK =>
      ⟨hcard K hK, (mem_contours.1 (mem_filter.1 hK).1).2⟩
  rw [Nat.mul_div_cancel_left k two_pos] at hcount
  calc _ ≤ (((k - 1) * 3 ^ (2 * k - 1) : ℕ) : ℝ) * Real.exp (-(2 * β)) ^ (2 * k) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcount) (by positivity)
    _ = ((k - 1 : ℕ) : ℝ) * z ^ k / 3 := by
        rcases k with _ | k
        · simp
        · rw [hz, hu, mul_pow, ← pow_mul, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
            show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul]
          push_cast
          ring

private theorem mean_mono (β : ℝ) {Λ : Finset (ι → ℤ)} {f g : Config ι → ℝ} {η : Config ι}
    (h : ∀ ξ, f (glue Λ ξ η) ≤ g (glue Λ ξ η)) : mean β Λ f η ≤ mean β Λ g η :=
  div_le_div_of_nonneg_right
    (sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (h ξ) (weight_pos _ _ _).le)
    (partition_pos _ _ _).le

/-- The mean of a finite sum is the sum of the means. -/
theorem mean_sum {α : Type*} (β : ℝ) (Λ : Finset (ι → ℤ)) (s : Finset α)
    (f : α → Config ι → ℝ) (η : Config ι) :
    mean β Λ (fun τ => ∑ a ∈ s, f a τ) η = ∑ a ∈ s, mean β Λ (f a) η := by
  unfold mean
  rw [← sum_div, sum_comm]
  simp only [mul_sum]

/-- Peierls' bound for the finite sums, in a region that contains the interiors of the contours
at it. -/
private theorem mean_minus_le [Nontrivial ι] {β : ℝ} (hβ : 9 * Real.exp (-(4 * β)) < 1)
    {Λ : Finset (ι → ℤ)} (hΛ : ∀ S K, IsInterior S K → K ⊆ touching Λ → S ⊆ Λ) (x : ι → ℤ) :
    mean β Λ (fun τ => if τ x = false then 1 else 0) (fun _ => true) ≤ peierlsBound β := by
  refine le_trans ?_ (sum_contours_le hβ Λ x)
  refine le_trans (mean_mono β (g := fun τ => ∑ K ∈ contours Λ x,
    if ∀ b ∈ K, τ b.1 ≠ τ (shift b.1 b.2 1) then 1 else 0) fun ξ => ?_) ?_
  · split_ifs with hx
    · obtain ⟨K, hK, hb⟩ := exists_contour ξ hx
      refine le_trans (le_of_eq (ite_eq_left hb).symm) (single_le_sum (f := fun K =>
        if ∀ b ∈ K, glue Λ ξ (fun _ => true) b.1 ≠
          glue Λ ξ (fun _ => true) (shift b.1 b.2 1) then (1 : ℝ) else 0)
        (fun K _ => ?_) hK)
      split_ifs <;> norm_num
    · exact sum_nonneg fun K _ => by split_ifs <;> norm_num
  · rw [mean_sum]
    refine sum_le_sum fun K hK => ?_
    obtain ⟨hKΛ, -, S, hS, -⟩ := mem_contours.1 hK
    exact mean_contour_le β hS (hΛ S K hS hKΛ) _

omit [Fintype ι] [DecidableEq ι] in
/-- The event that the spin at `x` is `b` is measurable. -/
theorem measurableSet_spin_eq (x : ι → ℤ) (b : Bool) :
    MeasurableSet {τ : Config ι | τ x = b} :=
  measurableSet_eq_fun (measurable_pi_apply x) measurable_const

/-- **Peierls' bound.** Let `d ≥ 2` and `z = 9 exp (-4 β) < 1`. With plus spins outside a box, the
spin at any site is minus with probability at most `z² / (3 (1 - z)²)`. The bound does not depend on
the box, the site or the dimension. -/
theorem isingSpec_minus_le [Nontrivial ι] {β : ℝ} (hβ : 9 * Real.exp (-(4 * β)) < 1)
    (lo hi x : ι → ℤ) :
    ((isingSpec ι β).condDist (Icc lo hi) (fun _ => true) {τ | τ x = false}).toReal ≤
      peierlsBound β := by
  rw [isingSpec_condDist, toReal_boxLaw β _ _ (measurableSet_spin_eq x false)]
  have h : ({τ : Config ι | τ x = false}.indicator 1 : Config ι → ℝ) =
      fun τ => if τ x = false then 1 else 0 := by
    funext τ
    simp [Set.indicator_apply]
  rw [h]
  exact mean_minus_le hβ (fun S K hS hK => hS.subset_box hK) x

/-! ### The magnetisation -/

/-- Turning over all spins exchanges the two boundary conditions. -/
theorem mean_not (β : ℝ) (Λ : Finset (ι → ℤ)) (f : Config ι → ℝ) (η : Config ι) :
    mean β Λ f (fun x => !η x) = mean β Λ (fun τ => f fun x => !τ x) η := by
  have hinv : Function.Involutive fun (ξ : Λ → Bool) x => !ξ x := fun ξ => by simp
  have hglue (ξ : Λ → Bool) :
      glue Λ (fun x => !ξ x) (fun x => !η x) = fun x => !glue Λ ξ η x := funext fun x => by
    by_cases hx : x ∈ Λ
    · simp only [glue_mem _ _ hx]
    · simp only [glue_notMem _ _ hx]
  have hw (ξ : Λ → Bool) : weight β Λ (glue Λ (fun x => !ξ x) fun x => !η x) =
      weight β Λ (glue Λ ξ η) := by
    rw [hglue, weight, weight, bondSum, bondSum]
    simp only [spin_not, neg_mul_neg]
  unfold mean partition
  rw [← Equiv.sum_comp hinv.toPerm,
    ← Equiv.sum_comp hinv.toPerm fun ξ => weight β Λ (glue Λ ξ fun x => !η x)]
  simp only [Function.Involutive.coe_toPerm, hw]
  simp only [hglue]

omit [Fintype ι] [DecidableEq ι] in
/-- The mean spin is one minus twice the probability of a minus spin. -/
private theorem integral_spin (μ : Measure (Config ι)) [IsProbabilityMeasure μ]
    (x : ι → ℤ) : ∫ τ, spin (τ x) ∂μ = 1 - 2 * (μ {τ | τ x = false}).toReal := by
  have hm : MeasurableSet {τ : Config ι | τ x = false} := measurableSet_spin_eq x false
  have h : (fun τ : Config ι => spin (τ x)) =
      fun τ => 1 - 2 * {τ : Config ι | τ x = false}.indicator (1 : Config ι → ℝ) τ := by
    funext τ
    cases hx : τ x <;> norm_num [spin, Set.indicator_apply, hx]
  have hi : Integrable ({τ : Config ι | τ x = false}.indicator (1 : Config ι → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hm
  rw [h, integral_sub (integrable_const _) (hi.const_mul 2), integral_const_mul,
    integral_indicator_one hm, integral_const, probReal_univ, smul_eq_mul, one_mul,
    measureReal_def]

/-- The mean spin at any site of a box with plus spins outside is at least
`1 - 2 peierlsBound β`. -/
theorem magnetisation_plus_ge [Nontrivial ι] {β : ℝ} (hβ : 9 * Real.exp (-(4 * β)) < 1)
    (lo hi x : ι → ℤ) :
    1 - 2 * peierlsBound β ≤
      ∫ τ, spin (τ x) ∂((isingSpec ι β).condDist (Icc lo hi) fun _ => true) := by
  rw [integral_spin]
  linarith [isingSpec_minus_le hβ lo hi x]

/-- With minus spins outside the box the mean spin is the negative of the one with plus spins. -/
theorem magnetisation_minus (β : ℝ) (Λ : Finset (ι → ℤ)) (x : ι → ℤ) :
    ∫ τ, spin (τ x) ∂((isingSpec ι β).condDist Λ fun _ => false) =
      -∫ τ, spin (τ x) ∂((isingSpec ι β).condDist Λ fun _ => true) := by
  rw [isingSpec_condDist, isingSpec_condDist, integral_boxLaw, integral_boxLaw]
  refine (mean_not β Λ (fun τ => spin (τ x)) fun _ => true).trans ?_
  simp only [spin_not]
  unfold mean
  simp only [mul_neg, sum_neg_distrib, neg_div]

private theorem peierlsBound_le {β z₀ : ℝ} (h : 9 * Real.exp (-(4 * β)) ≤ z₀) (h1 : z₀ < 1) :
    peierlsBound β ≤ z₀ ^ 2 / (3 * (1 - z₀) ^ 2) := by
  have h0 : 0 < 9 * Real.exp (-(4 * β)) := by positivity
  have h2 : 0 < 1 - z₀ := by linarith
  unfold peierlsBound
  gcongr

/-- For `β ≥ 7/10` the series converges and Peierls' bound is below `1/2`. -/
theorem peierlsBound_of_seven_tenths_le {β : ℝ} (hβ : 7 / 10 ≤ β) :
    9 * Real.exp (-(4 * β)) < 1 ∧ peierlsBound β ≤ 49 / 100 := by
  have h1 : (16.43 : ℝ) ≤ Real.exp (14 / 5) := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (Real.exp_pos _).le ?_
    rw [← Real.exp_natCast_mul, show ((5 : ℕ) : ℝ) * (14 / 5) = (14 : ℕ) * 1 by norm_num,
      Real.exp_natCast_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 14)
  have h2 : Real.exp (-(4 * β)) ≤ (16.43 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num) (h1.trans (Real.exp_le_exp.2 (by linarith)))
  have h3 : 9 * Real.exp (-(4 * β)) ≤ 0.5479 := by
    refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans (by norm_num)
  exact ⟨h3.trans_lt (by norm_num), (peierlsBound_le h3 (by norm_num)).trans (by norm_num)⟩

/-- For `β ≥ 1` Peierls' bound is at most `1/75`. -/
theorem peierlsBound_of_one_le {β : ℝ} (hβ : 1 ≤ β) : peierlsBound β ≤ 1 / 75 := by
  have h1 : (54 : ℝ) ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4)
  have h2 : Real.exp (-(4 * β)) ≤ (54 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num) (h1.trans (Real.exp_le_exp.2 (by linarith)))
  have h3 : 9 * Real.exp (-(4 * β)) ≤ 1 / 6 := by
    refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans (by norm_num)
  exact (peierlsBound_le h3 (by norm_num)).trans (by norm_num)

/-- For `β ≥ 1` the mean spin with plus spins outside the box is at least `73/75`. -/
theorem magnetisation_plus_ge_of_one_le [Nontrivial ι] {β : ℝ} (hβ : 1 ≤ β) (lo hi x : ι → ℤ) :
    73 / 75 ≤ ∫ τ, spin (τ x) ∂((isingSpec ι β).condDist (Icc lo hi) fun _ => true) := by
  have h1 := magnetisation_plus_ge
    (peierlsBound_of_seven_tenths_le (β := β) (by linarith)).1 lo hi x
  have h2 := peierlsBound_of_one_le hβ
  linarith

/-- **The boundary condition is felt at any distance.** For `d ≥ 2`, `β ≥ 7/10`, every box and every
site the mean spins for plus and minus spins outside the box are at least `1/50` and at most
`-1/50`. -/
theorem magnetisation_gap [Nontrivial ι] {β : ℝ} (hβ : 7 / 10 ≤ β) (lo hi x : ι → ℤ) :
    1 / 50 ≤ ∫ τ, spin (τ x) ∂((isingSpec ι β).condDist (Icc lo hi) fun _ => true) ∧
      ∫ τ, spin (τ x) ∂((isingSpec ι β).condDist (Icc lo hi) fun _ => false) ≤ -(1 / 50) := by
  obtain ⟨h1, h2⟩ := peierlsBound_of_seven_tenths_le hβ
  have h3 := magnetisation_plus_ge h1 lo hi x
  rw [magnetisation_minus]
  constructor <;> linarith

/-! ### Infinite volume -/

/-- The cube of side `2 n + 1` around the origin. -/
def cube (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) : Finset (ι → ℤ) :=
  Icc (fun _ => -n) fun _ => n

/-- Every finite region lies in all large cubes. -/
theorem eventually_subset_cube (Λ : Finset (ι → ℤ)) :
    ∀ᶠ n in Filter.atTop, Λ ⊆ cube ι n := by
  filter_upwards [Filter.eventually_ge_atTop (∑ x ∈ Λ, ∑ j, (x j).natAbs)] with n hn x hx
  have h (j : ι) : (x j).natAbs ≤ n :=
    (single_le_sum (f := fun j => (x j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
      ((single_le_sum (f := fun x : ι → ℤ => ∑ j, (x j).natAbs) (fun _ _ => Nat.zero_le _)
        hx).trans hn)
  refine mem_Icc.2 ⟨fun j => ?_, fun j => ?_⟩
  · have := h j
    change -(n : ℤ) ≤ x j
    omega
  · have := h j
    change x j ≤ (n : ℤ)
    omega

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

/-- A measure that the averages over finite regions preserve is a Gibbs measure. It is enough to
test continuous functions. -/
theorem isGibbsMeasure_of_integral_mean (β : ℝ) (μ : Measure (Config ι)) [IsProbabilityMeasure μ]
    (h : ∀ (Λ : Finset (ι → ℤ)) (f : Config ι →ᵇ ℝ), ∫ τ, mean β Λ f τ ∂μ = ∫ τ, f τ ∂μ) :
    IsGibbsMeasure (isingSpec ι β) μ where
  dlr Λ A hA := by
    have hμ : μ.bind (boxKernel β Λ) = μ := by
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
      have h1 := ProbabilityTheory.Kernel.integral_comp (η := boxKernel β Λ)
        (κ := ProbabilityTheory.Kernel.const Unit μ) (a := ()) (f.integrable _)
      rw [ProbabilityTheory.Kernel.comp_apply, ProbabilityTheory.Kernel.const_apply] at h1
      rw [h1, ← h Λ f]
      exact integral_congr_ae (Filter.Eventually.of_forall fun η => integral_boxLaw β Λ η f)
    conv_lhs => rw [← hμ, Measure.bind_apply hA (boxKernel β Λ).measurable.aemeasurable]
    exact (integral_toReal ((boxKernel β Λ).measurable_coe hA).aemeasurable
      (Filter.Eventually.of_forall fun η => measure_lt_top (boxLaw β Λ η) A)).symm

/-- **Existence of infinite-volume limits.** For every `β` and every boundary condition `η` the laws
in the cubes have a limit point along some ultrafilter, and it is a Gibbs measure. -/
theorem exists_isGibbsMeasure_limit (β : ℝ) (η : Config ι) :
    ∃ μ : ProbabilityMeasure (Config ι), IsGibbsMeasure (isingSpec ι β) (μ : Measure (Config ι)) ∧
      ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.atTop ∧ ∀ f : Config ι →ᵇ ℝ,
        Filter.Tendsto (fun n => ∫ τ, f τ ∂((isingSpec ι β).condDist (cube ι n) η)) U
          (𝓝 (∫ τ, f τ ∂(μ : Measure (Config ι)))) := by
  let P : ℕ → ProbabilityMeasure (Config ι) := fun n => ⟨boxLaw β (cube ι n) η, inferInstance⟩
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have hU : (U : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le _
  obtain ⟨μ, -, hμ⟩ := isCompact_univ.ultrafilter_le_nhds (U.map P) (by simp)
  have hlim : ∀ f : Config ι →ᵇ ℝ, Filter.Tendsto (fun n => mean β (cube ι n) f η) U
      (𝓝 (∫ τ, f τ ∂(μ : Measure (Config ι)))) := fun f => by
    have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      (show Filter.Tendsto P U (𝓝 μ) from hμ) f
    exact this.congr fun n => integral_boxLaw β (cube ι n) η f
  refine ⟨μ, isGibbsMeasure_of_integral_mean β _ fun Λ f => ?_, U, hU, fun f => ?_⟩
  · let g : Config ι →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨mean β Λ f, continuous_mean β Λ f.continuous⟩
    refine tendsto_nhds_unique (hlim g) ((hlim f).congr' ?_)
    filter_upwards [hU (eventually_subset_cube Λ)] with n hn
    exact (mean_mean β hn f η).symm
  · exact (hlim f).congr fun n => (integral_boxLaw β (cube ι n) η f).symm

/-- **Two Gibbs measures.** Let `d ≥ 2` and `z = 9 exp (-4 β) < 1`. There are Gibbs measures
`μ` and `ν` of the Ising model on `ℤᵈ` with mean spin at least `1 - 2 peierlsBound β` and at most
`-(1 - 2 peierlsBound β)` at every site. They differ as soon as `peierlsBound β < 1/2`. They are
obtained as limit points for plus and minus boundary spins; convergence of the whole sequence is not
claimed. -/
theorem exists_isGibbsMeasure_plus_minus [Nontrivial ι] {β : ℝ}
    (hβ : 9 * Real.exp (-(4 * β)) < 1) :
    ∃ μ ν : ProbabilityMeasure (Config ι),
      IsGibbsMeasure (isingSpec ι β) (μ : Measure (Config ι)) ∧
      IsGibbsMeasure (isingSpec ι β) (ν : Measure (Config ι)) ∧
      (∀ x, 1 - 2 * peierlsBound β ≤ ∫ τ, spin (τ x) ∂(μ : Measure (Config ι))) ∧
      ∀ x, ∫ τ, spin (τ x) ∂(ν : Measure (Config ι)) ≤ -(1 - 2 * peierlsBound β) := by
  obtain ⟨μ, hμ, U, -, hU⟩ := exists_isGibbsMeasure_limit (ι := ι) β fun _ => true
  obtain ⟨ν, hν, V, -, hV⟩ := exists_isGibbsMeasure_limit (ι := ι) β fun _ => false
  let s : (ι → ℤ) → (Config ι →ᵇ ℝ) := fun x =>
    BoundedContinuousFunction.mkOfCompact ⟨fun τ => spin (τ x), continuous_spin x⟩
  refine ⟨μ, ν, hμ, hν, fun x => ?_, fun x => ?_⟩
  · exact ge_of_tendsto' (hU (s x)) fun n => magnetisation_plus_ge hβ _ _ x
  · refine le_of_tendsto' (hV (s x)) fun n => ?_
    refine (magnetisation_minus β (cube ι n) x).trans_le ?_
    exact neg_le_neg (magnetisation_plus_ge hβ _ _ x)

/-- **Non-uniqueness at low temperature in every dimension `d ≥ 2`.** For `β ≥ 7/10` the Ising model
on `ℤᵈ` without external field has two different Gibbs measures, one with mean spin at least `1/50`
at every site and one with mean spin at most `-1/50` at every site. That `μ ≠ ν` follows from the
two bounds on the mean spin. -/
theorem ising_not_unique {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 7 / 10 ≤ β) :
    ∃ μ ν : ProbabilityMeasure (Config (Fin d)),
      IsGibbsMeasure (isingSpec (Fin d) β) (μ : Measure (Config (Fin d))) ∧
      IsGibbsMeasure (isingSpec (Fin d) β) (ν : Measure (Config (Fin d))) ∧
      (∀ x, 1 / 50 ≤ ∫ τ, spin (τ x) ∂(μ : Measure (Config (Fin d)))) ∧
      (∀ x, ∫ τ, spin (τ x) ∂(ν : Measure (Config (Fin d))) ≤ -(1 / 50)) ∧ μ ≠ ν := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  obtain ⟨h1, h2⟩ := peierlsBound_of_seven_tenths_le hβ
  obtain ⟨μ, ν, hμ, hν, hp, hm⟩ := exists_isGibbsMeasure_plus_minus (ι := Fin d) h1
  have hp' : ∀ x, 1 / 50 ≤ ∫ τ, spin (τ x) ∂(μ : Measure (Config (Fin d))) := fun x =>
    le_trans (by linarith) (hp x)
  have hm' : ∀ x, ∫ τ, spin (τ x) ∂(ν : Measure (Config (Fin d))) ≤ -(1 / 50) := fun x =>
    (hm x).trans (by linarith)
  refine ⟨μ, ν, hμ, hν, hp', hm', ?_⟩
  rintro rfl
  have h3 := (hp' 0).trans (hm' 0)
  norm_num at h3

end

end SKEFTHawking.IsingOrder
