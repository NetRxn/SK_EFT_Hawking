import SKEFTHawking.LatticeGauge.AnnealedPathBound
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Ordered transport for a rectangular Wilson loop

At fixed horizontal data, each independent vertical slab supplies a pair of endpoint
matrices with an arbitrary joint law. The up and down sides are ordered products.
Averaging the loop composes matrix maps, preserving their order. We use the Euclidean
operator norm throughout.

The product law here concerns only the vertical variables at fixed horizontal data.
Identifying that law for a Gibbs measure, controlling each averaged slab and proving
joint rarity for the horizontal law are separate steps.
-/

open MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace SKEFTHawking.LatticeGauge.WilsonSlab

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ}

local notation "Mat" => Matrix ι ι ℂ
local notation "U" => unitary (Matrix ι ι ℂ)

omit [Nonempty ι] [DecidableEq ι] in
/-- The normalized real trace in the defining representation. -/
def readout (M : Mat) : ℝ := M.trace.re / Fintype.card ι

/-- No dimension factor remains after normalization. -/
theorem abs_readout_le (M : Mat) : |readout M| ≤ ‖M‖ := by
  have hp : 0 < (Fintype.card ι : ℝ) := by positivity
  rw [readout, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  simpa [mul_comm] using Finset.sum_le_sum
    (s := Finset.univ) (fun i _ ↦ Matrix.norm_apply_le_l2_opNorm M i i)

/-- The bottom slab acts last on the far horizontal edge. -/
def compose : {n : ℕ} → (Fin n → Mat → Mat) → Mat → Mat
  | 0, _, A => A
  | _ + 1, K, A => K 0 (compose (fun j ↦ K j.succ) A)

/-- Each intervening left and right unitary multiplication has norm cost one. -/
theorem norm_compose_le (K : Fin n → Mat → Mat) (L R : Fin n → U) (A : U)
    (b : Fin n → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hK : ∀ j M, ‖K j M‖ ≤ b j * ‖M‖) :
    ‖compose (fun j M ↦ (L j : Mat) * K j M * (R j : Mat)) A‖ ≤ ∏ j, b j := by
  induction n with
  | zero => simp [compose]
  | succ n ih =>
    rw [compose, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Fin.prod_univ_succ]
    exact (hK 0 _).trans (mul_le_mul_of_nonneg_left
      (ih (K ∘ Fin.succ) (L ∘ Fin.succ) (R ∘ Fin.succ) (b ∘ Fin.succ)
        (fun j ↦ hb _) (fun j ↦ hK _)) (hb 0))

/-- Unit steps are multiplied in increasing order of the slab label. -/
def rail (X : Fin n → U) : U := (List.ofFn X).prod

/-- Traverse the first rail, the far edge, and the second rail in reverse.
The near edge closes the loop before taking its trace. -/
def rectangle (X Y : Fin n → U) (A : U) : Mat :=
  (rail X : Mat) * (A : Mat) * star (rail Y : Mat)

variable {Z : Type*} [MeasurableSpace Z]

/-- Both endpoints in the same slab use the same sample. -/
def slab (ν : Measure Z) (X Y : Z → U) (M : Mat) : Mat :=
  ∫ z, (X z : Mat) * M * star (Y z : Mat) ∂ν

omit [Nonempty ι] in
private theorem rail_measurable (X : Fin n → Z → U)
    (hX : ∀ j, StronglyMeasurable fun z ↦ (X j z : Mat)) :
    StronglyMeasurable fun z ↦ (rail (fun j ↦ X j z) : Mat) := by
  induction n with
  | zero => simp only [rail, List.ofFn_zero, List.prod_nil]; exact stronglyMeasurable_const
  | succ n ih =>
    simp only [rail, List.ofFn_succ, List.prod_cons, Submonoid.coe_mul]
    exact (hX 0).mul (ih (X ∘ Fin.succ) (fun j ↦ hX _))

omit [Nonempty ι] in
private theorem integrable_rectangle (ν : Fin n → Measure Z) [∀ j, IsProbabilityMeasure (ν j)]
    (X Y : Fin n → Z → U) (A : U)
    (hX : ∀ j, StronglyMeasurable fun z ↦ (X j z : Mat))
    (hY : ∀ j, StronglyMeasurable fun z ↦ (Y j z : Mat)) :
    Integrable (fun z ↦ rectangle (fun j ↦ X j (z j)) (fun j ↦ Y j (z j)) A)
      (Measure.pi ν) := by
  have hx := rail_measurable (fun j (z : Fin n → Z) ↦ X j (z j))
    fun j ↦ (hX j).comp_measurable (measurable_pi_apply j)
  have hy := rail_measurable (fun j (z : Fin n → Z) ↦ Y j (z j))
    fun j ↦ (hY j).comp_measurable (measurable_pi_apply j)
  refine Integrable.of_bound
    ((hx.mul (stronglyMeasurable_const (b := (A : Mat)))).mul hy.star).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall fun z ↦ ?_
  exact CStarRing.norm_coe_unitary_le_one
    (rail (fun j ↦ X j (z j)) * A * star (rail (fun j ↦ Y j (z j))))

omit [Nonempty ι] in
private theorem integral_cons (ν : Fin (n + 1) → Measure Z) [∀ j, IsProbabilityMeasure (ν j)]
    (f : (Fin (n + 1) → Z) → Mat) (hf : Integrable f (Measure.pi ν)) :
    (∫ z, f z ∂Measure.pi ν) =
      ∫ x, ∫ y : Fin n → Z, f (Fin.cons x y) ∂Measure.pi (fun i ↦ ν i.succ) ∂ν 0 := by
  have he := (measurePreserving_piFinSuccAbove ν 0).symm
  rw [← he.integral_comp', integral_prod _ (by exact he.integrable_comp_of_integrable hf)]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.insertNth_zero, Fin.zero_succAbove, cast_eq]

omit [Nonempty ι] in
/-- Fubini on the product law peels off the first slab. The adjoint reverses the
second rail, so both endpoints act on the matrix of the remaining rectangle. -/
theorem integral_rectangle (ν : Fin n → Measure Z) [∀ j, IsProbabilityMeasure (ν j)]
    (X Y : Fin n → Z → U) (A : U)
    (hX : ∀ j, StronglyMeasurable fun z ↦ (X j z : Mat))
    (hY : ∀ j, StronglyMeasurable fun z ↦ (Y j z : Mat)) :
    (∫ z, rectangle (fun j ↦ X j (z j)) (fun j ↦ Y j (z j)) A ∂Measure.pi ν) =
      compose (fun j ↦ slab (ν j) (X j) (Y j)) A := by
  induction n with
  | zero => simp [rectangle, rail, compose]
  | succ n ih =>
    rw [integral_cons ν _ (integrable_rectangle ν X Y A hX hY), compose]
    let V := fun j : Fin n ↦ ν j.succ
    have hi := integrable_rectangle V (X ∘ Fin.succ) (Y ∘ Fin.succ) A
      (fun j ↦ hX _) (fun j ↦ hY _)
    have ht := ih V (X ∘ Fin.succ) (Y ∘ Fin.succ) (fun j ↦ hX _) (fun j ↦ hY _)
    dsimp only [V, Function.comp_def] at ht hi
    unfold slab at ht ⊢
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← ht, ← integral_const_mul_of_integrable hi,
      ← integral_mul_const_of_integrable (hi.const_mul _)]
    simp only [rectangle, rail, List.ofFn_succ, List.prod_cons, Submonoid.coe_mul, star_mul,
      Fin.cons_zero, Fin.cons_succ, mul_assoc]

omit [Nonempty ι] in
private theorem integral_readout {ν : Measure Z} {f : Z → Mat} (hf : Integrable f ν) :
    (∫ z, readout (f z) ∂ν) = readout (∫ z, f z ∂ν) := by
  let tr : Mat →L[ℝ] ℝ :=
    Complex.reCLM.comp (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  unfold readout
  rw [integral_div]
  exact congrArg (fun a : ℝ ↦ a / Fintype.card ι) (tr.integral_comp_comm hf)

/-- The fixed-field Wilson observable averages the scalar trace of the closed loop. -/
def wilson (ν : Fin n → Measure Z) (X Y : Fin n → Z → U) (A C : U) : ℝ :=
  ∫ z, readout ((C : Mat) * rectangle (fun j ↦ X j (z j)) (fun j ↦ Y j (z j)) A)
    ∂Measure.pi ν

omit [Nonempty ι] in
theorem wilson_eq (ν : Fin n → Measure Z) [∀ j, IsProbabilityMeasure (ν j)]
    (X Y : Fin n → Z → U) (A C : U)
    (hX : ∀ j, StronglyMeasurable fun z ↦ (X j z : Mat))
    (hY : ∀ j, StronglyMeasurable fun z ↦ (Y j z : Mat)) :
    wilson ν X Y A C =
      readout ((C : Mat) * compose (fun j ↦ slab (ν j) (X j) (Y j)) A) := by
  have hi := integrable_rectangle ν X Y A hX hY
  rw [wilson, integral_readout (hi.const_mul _), integral_const_mul_of_integrable hi,
    integral_rectangle ν X Y A hX hY]

/-- The two horizontal edges have unit norm. Only the slab estimates contribute
to the bound, with one factor for every independent vertical sample. -/
theorem abs_wilson_le (ν : Fin n → Measure Z) [∀ j, IsProbabilityMeasure (ν j)]
    (X Y : Fin n → Z → U) (A C : U)
    (hX : ∀ j, StronglyMeasurable fun z ↦ (X j z : Mat))
    (hY : ∀ j, StronglyMeasurable fun z ↦ (Y j z : Mat))
    (b : Fin n → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hK : ∀ j M, ‖slab (ν j) (X j) (Y j) M‖ ≤ b j * ‖M‖) :
    |wilson ν X Y A C| ≤ ∏ j, b j := by
  rw [wilson_eq ν X Y A C hX hY]
  refine (abs_readout_le _).trans ?_
  rw [CStarRing.norm_coe_unitary_mul]
  simpa using norm_compose_le (fun j ↦ slab (ν j) (X j) (Y j)) (fun _ ↦ 1) (fun _ ↦ 1)
    A b hb hK

open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

omit [Nonempty ι] in
private theorem measurable_composition (κ : Fin n → Kernel Ω Z) [∀ j, IsMarkovKernel (κ j)]
    (X Y : Ω → Fin n → Z → U) (A : Ω → U)
    (hX : ∀ j, StronglyMeasurable fun p : Ω × Z ↦ (X p.1 j p.2 : Mat))
    (hY : ∀ j, StronglyMeasurable fun p : Ω × Z ↦ (Y p.1 j p.2 : Mat))
    (hA : StronglyMeasurable fun x ↦ (A x : Mat)) :
    StronglyMeasurable fun x ↦
      compose (fun j ↦ slab (κ j x) (X x j) (Y x j)) (A x) := by
  induction n with
  | zero => simpa only [compose] using hA
  | succ n ih =>
    have ht := ih (fun j ↦ κ j.succ) (fun x j ↦ X x j.succ) (fun x j ↦ Y x j.succ)
      (fun j ↦ hX _) (fun j ↦ hY _)
    have hm := ((hX 0).mul (ht.comp_measurable (measurable_fst (β := Z)))).mul (hY 0).star
    simp only [compose]
    exact hm.integral_kernel_prod_right' (κ := κ 0)

omit [Nonempty ι] in
/-- Measurability in the horizontal field follows by successively integrating
against the vertical kernels, even when their laws vary with that field. -/
theorem stronglyMeasurable_wilson (κ : Fin n → Kernel Ω Z) [∀ j, IsMarkovKernel (κ j)]
    (X Y : Ω → Fin n → Z → U) (A C : Ω → U)
    (hX : ∀ j, StronglyMeasurable fun p : Ω × Z ↦ (X p.1 j p.2 : Mat))
    (hY : ∀ j, StronglyMeasurable fun p : Ω × Z ↦ (Y p.1 j p.2 : Mat))
    (hA : StronglyMeasurable fun x ↦ (A x : Mat))
    (hC : StronglyMeasurable fun x ↦ (C x : Mat)) :
    StronglyMeasurable fun x ↦ wilson (fun j ↦ κ j x) (X x) (Y x) (A x) (C x) := by
  have h (x : Ω) := wilson_eq (fun j ↦ κ j x) (X x) (Y x) (A x) (C x)
    (fun j ↦ (hX j).comp_measurable measurable_prodMk_left)
    (fun j ↦ (hY j).comp_measurable measurable_prodMk_left)
  simp_rw [h]
  let tr : Mat →L[ℝ] ℝ :=
    Complex.reCLM.comp (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  have hr : Continuous (readout (ι := ι)) := tr.continuous.div_const _
  exact hr.comp_stronglyMeasurable (hC.mul (measurable_composition κ X Y A hX hY hA))

open AnnealedPathBound

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

open scoped Classical in
/-- A bound on each matrix map in terms of the number of good sites on each path
suffices for decay of the annealed rectangular loop. The horizontal events may be
correlated across all slab labels. -/
theorem abs_integral_wilson_le
    (κ : Fin n → Kernel Ω Z) [∀ j, IsMarkovKernel (κ j)]
    (X Y : Ω → Fin n → Z → U) (A C : Ω → U)
    (hX : ∀ j, StronglyMeasurable fun p : Ω × Z ↦ (X p.1 j p.2 : Mat))
    (hY : ∀ j, StronglyMeasurable fun p : Ω × Z ↦ (Y p.1 j p.2 : Mat))
    (hA : StronglyMeasurable fun x ↦ (A x : Mat))
    (hC : StronglyMeasurable fun x ↦ (C x : Mat))
    {I P : Fin n → Type*} [∀ j, Fintype (P j)]
    {bad : (Σ j, I j) → Set Ω} (hm : ∀ i, MeasurableSet (bad i))
    {ρ r : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1 / 16) (hr : 0 ≤ r) (hr' : r ≤ 1 / 32)
    (joint : ∀ t : Finset (Σ j, I j), μ.real (⋂ i ∈ t, bad i) ≤ r ^ t.card)
    (sites : ∀ j, P j → Finset (I j)) {k : ℕ} (hk : 1 ≤ k)
    (lower : ∀ j p, k ≤ (sites j p).card)
    (count : ∀ j, ∀ ℓ ≥ k,
      (Finset.univ.filter fun p ↦ (sites j p).card = ℓ).card ≤ 16 * 8 ^ (ℓ - 1))
    (fixed : ∀ᵐ x ∂μ, ∀ j M, ‖slab (κ j x) (X x j) (Y x j) M‖ ≤
      (∑ p, ρ ^ ((sites j p).filter fun i ↦ x ∉ bad ⟨j, i⟩).card) * ‖M‖) :
    |∫ x, wilson (fun j ↦ κ j x) (X x) (Y x) (A x) (C x) ∂μ| ≤
      (8 * (3 / 4) ^ k) ^ n := by
  have hg := stronglyMeasurable_wilson κ X Y A C hX hY hA hC
  have ht := AnnealedPathBound.abs_integral_le hm hρ hρ' hr hr' joint sites hk lower count
    hg.aestronglyMeasurable
  rw [Fintype.card_fin] at ht
  apply ht
  filter_upwards [fixed] with x hx
  let b := fun j ↦ ∑ p, ρ ^ ((sites j p).filter fun i ↦ x ∉ bad ⟨j, i⟩).card
  have hb : ∀ j, 0 ≤ b j := fun j ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg hρ _
  exact (abs_wilson_le (fun j ↦ κ j x) (X x) (Y x) (A x) (C x)
    (fun j ↦ (hX j).comp_measurable measurable_prodMk_left)
    (fun j ↦ (hY j).comp_measurable measurable_prodMk_left) b hb hx).trans
      (prod_le_pathProduct sites x hb fun _ ↦ le_rfl)

end SKEFTHawking.LatticeGauge.WilsonSlab
