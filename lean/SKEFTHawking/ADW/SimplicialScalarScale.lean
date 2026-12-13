import SKEFTHawking.ADW.SimplicialScalarRoot
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Positive scalar-source zeros in the original variables

Conditional on the continuous coefficient functions and their specified values
in SimplicialScalarRoot, the finite normalization has a unique simple positive
zero at small nonzero real coupling. The limit is for its fourth power divided
by the squared coupling. The source interval shrinks with the coupling.
No statement about a volume limit or a physical energy scale follows.
-/

namespace SKEFTHawking.ADW.SimplicialScalarRoot
open Filter Topology
noncomputable section

namespace Coefficients

variable (p : Coefficients)

/-- Return to the variables in the source calculation. -/
def partition (g h : ℝ) := p.F (g^2) (h^4)

private theorem square_source :
    Tendsto (fun g : ℝ ↦ g^2) (𝓝[≠] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ)
      ((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0)).pow 2))
  · filter_upwards [self_mem_nhdsWithin] with g hg
    exact sq_pos_of_ne_zero (show g ≠ 0 from hg)

/-- Simple positive zero for both signs of the original real coupling. -/
theorem positive_source :
    ∀ᶠ g in 𝓝[≠] (0 : ℝ), ∃ h : ℝ, 0 < h ∧ p.partition g h = 0 ∧
      0 < deriv (p.partition g) h ∧ ∀ y : ℝ, 0 < y → p.partition g y = 0 → y = h := by
  filter_upwards [square_source.eventually p.eventually_unique_root] with g hg
  obtain ⟨z,hz,he,hdz,hu⟩ := hg
  let h := Real.sqrt (Real.sqrt z)
  have hh : 0 < h := by unfold h; positivity
  have eq : h ^ 4 = z := by
    rw [show 4 = 2 * 2 from rfl, pow_mul]
    simp [h, Real.sq_sqrt hz.le]
  refine ⟨h,hh,by rwa [partition, eq],?_,?_⟩
  · have hf := ((p.differentiable_F (g^2) (h^4)).hasDerivAt).comp h (hasDerivAt_pow 4 h)
    change 0 < deriv (p.F (g^2) ∘ fun t : ℝ ↦ t^4) h
    rw [hf.deriv, eq]
    positivity
  · intro y hy hyz
    have e : y^4 = h^4 := (hu _ (pow_pos hy 4) hyz).trans eq.symm
    exact (pow_left_inj₀ hy.le hh.le (by decide : (4 : ℕ) ≠ 0)).mp e

private def test (c w : ℝ) : ℝ :=
  c^7 * w^6 + p.A w * c^6 * w^5 + p.B w * c^5 * w^4 + p.D w * c^4 * w^3 +
    p.E w * c^3 * w^2 + p.G w * c^2 * w + p.C w * c + p.H w

private theorem test_cont (c : ℝ) : ContinuousAt (p.test c) 0 := by
  have hw : ContinuousAt (fun w : ℝ => w) 0 := continuousAt_id
  exact (((((((continuousAt_const (y := c^7)).mul (hw.pow 6)).add
    ((p.contA.mul continuousAt_const).mul (hw.pow 5))).add
    ((p.contB.mul continuousAt_const).mul (hw.pow 4))).add
    ((p.contD.mul continuousAt_const).mul (hw.pow 3))).add
    ((p.contE.mul continuousAt_const).mul (hw.pow 2))).add
    ((p.contG.mul continuousAt_const).mul hw)).add
    (p.contC.mul continuousAt_const) |>.add p.contH

private theorem test_eq (c w : ℝ) : p.F w (c*w) = p.test c w * w := by
  unfold F test
  ring

/-- Squeeze the fourth power of any root between two coupling rays. Continuity of
the seven coefficient functions suffices for the leading asymptotic. -/
theorem scale_limit
    {r : ℝ → ℝ} (hr : ∀ᶠ g in 𝓝[≠] (0 : ℝ), p.partition g (r g) = 0) :
    Tendsto (fun g ↦ r g ^ 4 / g ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (2549 / 193374000 : ℝ)) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    have ht : p.test c 0 < 0 := by
      simp [test, p.C0, p.H0]
      linarith
    filter_upwards [square_source.eventually p.eventually_strictMono,hr,
      square_source.eventually (mem_nhdsWithin_of_mem_nhds
        ((p.test_cont c).eventually (gt_mem_nhds ht))), self_mem_nhdsWithin] with g hg hz h hg0
    have hp := sq_pos_of_ne_zero (show g ≠ 0 from hg0)
    rw [lt_div_iff₀ hp, ← hg.lt_iff_lt, test_eq, show p.F (g^2) (r g ^ 4) = 0 from hz]
    exact mul_neg_of_neg_of_pos h hp
  · intro c hc
    have ht : 0 < p.test c 0 := by
      simp [test, p.C0, p.H0]
      linarith
    filter_upwards [square_source.eventually p.eventually_strictMono,hr,
      square_source.eventually (mem_nhdsWithin_of_mem_nhds
        ((p.test_cont c).eventually (lt_mem_nhds ht))), self_mem_nhdsWithin] with g hg hz h hg0
    have hp := sq_pos_of_ne_zero (show g ≠ 0 from hg0)
    rw [div_lt_iff₀ hp, ← hg.lt_iff_lt, test_eq, show p.F (g^2) (r g ^ 4) = 0 from hz]
    exact mul_pos h hp

/-- A fixed positive source interval eventually contains a partition zero.
This varies the coupling at fixed volume. -/
theorem interval_obstruction {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ g in 𝓝[≠] (0 : ℝ), ∃ h ∈ Set.Ioo 0 δ, p.partition g h = 0 := by
  have hc : ContinuousAt (fun w ↦ p.F w (δ^4)) 0 := by
    unfold F
    have := p.contA
    have := p.contB
    have := p.contD
    have := p.contE
    have := p.contG
    have := p.contC
    have := p.contH
    fun_prop
  have ht : 0 < p.F 0 (δ^4) := by
    simp [F,p.A0,p.B0,p.D0,p.E0,p.G0,p.C0]
    positivity
  filter_upwards [p.positive_source, square_source.eventually p.eventually_strictMono,
    square_source.eventually (mem_nhdsWithin_of_mem_nhds
      (hc.eventually (lt_mem_nhds ht)))] with g hg hm hp
  obtain ⟨h,hh,he,_⟩ := hg
  refine ⟨h, ⟨hh, ?_⟩, he⟩
  by_contra! hn
  have hle := hm.monotone (pow_le_pow_left₀ hδ.le hn 4)
  exact (not_lt_of_ge hle) (he.trans_lt hp)

end Coefficients

end
end SKEFTHawking.ADW.SimplicialScalarRoot
