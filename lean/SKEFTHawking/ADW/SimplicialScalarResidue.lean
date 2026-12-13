import SKEFTHawking.ADW.SimplicialExchange
import SKEFTHawking.ADW.SimplicialScalarScale
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A noncancellation test for the total scalar insertion

The numerator is the sum of on-site scalar insertions with the same weight.
Differentiating the finite expansion initially lowers the cutoff by one.
At saturation the missing term is zero. Coefficient integrability, exact
identification with the real polynomial and its simple root are explicit inputs.
A punctured real limit says nothing about the totalized quotient at the zero.
No fixed component, separated time channel or thermodynamic claim is implied.
-/
namespace SKEFTHawking.ADW.SimplicialSelection
open FiniteGrassmannCoframe FiniteGrassmannDiracBerezin FiniteGrassmannEvaluation
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

variable {L : Torus} {Ω : Type} [MeasurableSpace Ω]

theorem scalar_derivative (μ : Measure Ω) (q e b : Ω → Grassmann L)
    (cut n : ℕ) (hi : ∀ k ≤ n+1, Integrable (coeff q e b 1 cut k) μ) (h : ℝ) :
    HasDerivAt (integrated μ q e b 1 cut (n+1))
      (integrated μ q e b b cut n h) h := by
  have shift (k : ℕ) : coeff q e b b cut k = coeff q e b 1 cut (k+1) := by
    funext w
    simp [coeff,pow_succ']
  have hb : ∀ k ≤ n, Integrable (coeff q e b b cut k) μ :=
    fun k hk ↦ by rw [shift]; exact hi _ (by omega)
  rw [funext (integral_expansion μ q e b 1 cut (n+1) hi), integral_expansion μ q e b b cut n hb]
  simp only [smul_eq_mul,shift,Finset.sum_range_succ' (n := n+1)]
  simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_mul]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro k hk
  have dh := (Complex.ofRealCLM.hasDerivAt (x := h)).pow (k+1)
  refine (((dh.const_mul (((k+1).factorial : ℂ)⁻¹)).mul_const _).congr_deriv ?_)
  simp [Nat.factorial_succ]
  field_simp
  simp

theorem simple_residue {Z N : ℝ → ℝ} {r : ℝ} (hz : Z r = 0)
    (hd : HasDerivAt Z (N r) r) (hne : N r ≠ 0) (hc : ContinuousAt N r) :
    Tendsto (fun h ↦ (h-r) * (N h / Z h)) (𝓝[≠] r) (𝓝 1) := by
  have ht := (hc.tendsto.mono_left nhdsWithin_le_nhds).div hd.tendsto_slope hne
  rw [div_self hne] at ht
  exact ht.congr (fun h ↦ by rw [Pi.div_apply,slope_def_field,hz,sub_zero,div_div_eq_mul_div];ring)

open SimplicialScalarRoot

theorem coupled_residue (p : Coefficients) (μ : Measure Ω) (q e b : Ω → Grassmann L)
    (cut n : ℕ) (hi : ∀ k ≤ n+1, Integrable (coeff q e b 1 cut k) μ)
    (g r : ℝ) (hz : p.partition g r = 0) (hd : 0 < deriv (p.partition g) r)
    (hp : ∀ h, integrated μ q e b 1 cut (n+1) h = (p.partition g h : ℂ)) :
    let N := fun h ↦ (integrated μ q e b b cut n h).re
    N r ≠ 0 ∧ Tendsto (fun h ↦ (h-r) * (N h / p.partition g h)) (𝓝[≠] r) (𝓝 1) := by
  intro N
  have d : HasDerivAt (p.partition g) (N r) r := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (scalar_derivative μ q e b cut n hi r)
    rw [funext hp] at h
    exact h
  have hn : N r ≠ 0 := by rw [d.deriv] at hd;exact hd.ne'
  refine ⟨hn, simple_residue hz d hn ?_⟩
  have hb : ∀ k ≤ n, Integrable (coeff q e b b cut k) μ := by
    intro k hk
    have hk' : coeff q e b b cut k = coeff q e b 1 cut (k+1) := by
      funext w
      simp [coeff,pow_succ']
    rw [hk']
    exact hi _ (by omega)
  exact Complex.continuous_re.continuousAt.comp
    ((differentiable_integrated μ q e b b cut n hb r).continuousAt)

theorem insertion_cutoff (μ : Measure Ω) (q e b : Ω → Grassmann L)
    (cut n : ℕ) (hb : ∀ w, b w ∈ grade L 2)
    (hn : 4 * volume L ≤ n+1) (h : ℝ) :
    integrated μ q e b b cut (n+1) h = integrated μ q e b b cut n h := by
  unfold integrated
  congr 1
  funext w
  rw [inserted_sum,inserted_sum,Finset.sum_range_succ]
  have hg := SetLike.pow_mem_graded (n+2) (hb w)
  simp only [smul_eq_mul] at hg
  rw [grade_above_dimension L _ (by omega),Submodule.mem_bot] at hg
  rw [← pow_succ',hg,zero_mul,map_zero,smul_zero,add_zero]

/-- A simple zero forces a unit residue in the total scalar insertion channel,
provided the same integrated weight really is the given real polynomial. -/
theorem scalar_residue (p : Coefficients) (μ : Measure Ω) (q e b : Ω → Grassmann L)
    (cut n : ℕ) (hi : ∀ k ≤ n+1, Integrable (coeff q e b 1 cut k) μ)
    (hb : ∀ w, b w ∈ grade L 2) (hn : 4 * volume L ≤ n+1)
    (g r : ℝ) (hz : p.partition g r = 0) (hd : 0 < deriv (p.partition g) r)
    (hp : ∀ h, integrated μ q e b 1 cut (n+1) h = (p.partition g h : ℂ)) :
    let Z := integrated μ q e b 1 cut (n+1)
    let N := integrated μ q e b b cut (n+1)
    (N r).re ≠ 0 ∧ Tendsto (fun h ↦ (h-r) * (N h / Z h).re) (𝓝[≠] r) (𝓝 1) := by
  have H := coupled_residue p μ q e b cut n hi g r hz hd hp
  dsimp only
  simp_rw [insertion_cutoff μ q e b cut n hb hn,hp,Complex.div_ofReal_re]
  exact H

/-- At least one on-site spin trace contributes at a simple root.
This gives no separated time correlator. -/
theorem site_witness (p : Coefficients) (μ : Measure Ω) (q e : Ω → Grassmann L)
    (cut n : ℕ) (hi : ∀ k ≤ n+1, Integrable (coeff q e (fun _ ↦ scalarSource L) 1 cut k) μ)
    (hn : 4 * volume L ≤ n+1)
    (g r : ℝ) (hz : p.partition g r = 0) (hd : 0 < deriv (p.partition g) r)
    (hp : ∀ h, integrated μ q e (fun _ ↦ scalarSource L) 1 cut (n+1) h = (p.partition g h : ℂ))
    (hint : ∀ x : Site L, Integrable (fun w ↦ inserted cut (n+1) (q w) (e w)
        (scalarSource L) (bilinear L x x 1) r) μ) :
    ∃ x : Site L, (integrated μ q e (fun _ ↦ scalarSource L) (fun _ ↦ bilinear L x x 1)
      cut (n+1) r).re ≠ 0 := by
  let b : Ω → Grassmann L := fun _ ↦ scalarSource L
  have A := (scalar_residue p μ q e b cut n hi (fun _ ↦ scalarSource_grade L)
    hn g r hz hd hp).1
  have H : integrated μ q e b b cut (n+1) r =
      ∑ x, integrated μ q e b (fun _ ↦ bilinear L x x 1) cut (n+1) r := by
    unfold integrated
    rw [← integral_finsetSum _ (fun x _ ↦ hint x)]
    congr 1
    funext w
    simp [inserted,b,scalarSource,Finset.sum_mul]
  rw [H,Complex.re_sum] at A
  by_contra! hall
  exact A (Finset.sum_eq_zero fun i _ ↦ hall i)
end
end SKEFTHawking.ADW.SimplicialSelection
