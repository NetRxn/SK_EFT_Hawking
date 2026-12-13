import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A simple positive root for a finite simplicial scalar polynomial

The coefficient functions and their values at zero are inputs. Completing squares gives
a derivative bound uniform in the scalar variable. The theorem concerns this finite
polynomial and leaves the derivation of its coefficients from the model open.
-/

namespace SKEFTHawking.ADW.SimplicialScalarRoot

open Filter Topology

noncomputable section

/-- Coefficients of the monic degree-seven polynomial in `z`, with constant term `w * H w`. -/
structure Coefficients where
  A : ℝ → ℝ
  B : ℝ → ℝ
  D : ℝ → ℝ
  E : ℝ → ℝ
  G : ℝ → ℝ
  C : ℝ → ℝ
  H : ℝ → ℝ
  contA : ContinuousAt A 0
  contB : ContinuousAt B 0
  contD : ContinuousAt D 0
  contE : ContinuousAt E 0
  contG : ContinuousAt G 0
  contC : ContinuousAt C 0
  contH : ContinuousAt H 0
  A0 : A 0 = 0
  B0 : B 0 = 32 / 3
  D0 : D 0 = 0
  E0 : E 0 = 12071 / 375
  G0 : G 0 = 0
  C0 : C 0 = 28648 / 5625
  H0 : H 0 = -2549 / 37968750

namespace Coefficients

variable (p : Coefficients)

/-- Evaluate the polynomial at coupling parameter `w` and scalar argument `z`. -/
def F (w z : ℝ) : ℝ :=
  z ^ 7 + p.A w * z ^ 6 + p.B w * z ^ 5 + p.D w * z ^ 4 + p.E w * z ^ 3 +
    p.G w * z ^ 2 + p.C w * z + w * p.H w

private theorem hasDerivAt_F (w z : ℝ) :
    HasDerivAt (p.F w)
      (7 * z ^ 6 + p.A w * (6 * z ^ 5) + p.B w * (5 * z ^ 4) + p.D w * (4 * z ^ 3) +
        p.E w * (3 * z ^ 2) + p.G w * (2 * z) + p.C w) z := by
  have h := (hasDerivAt_pow 7 z)
    |>.add ((hasDerivAt_pow 6 z).const_mul (p.A w))
    |>.add ((hasDerivAt_pow 5 z).const_mul (p.B w))
    |>.add ((hasDerivAt_pow 4 z).const_mul (p.D w))
    |>.add ((hasDerivAt_pow 3 z).const_mul (p.E w))
    |>.add ((hasDerivAt_pow 2 z).const_mul (p.G w))
    |>.add ((hasDerivAt_id' z).const_mul (p.C w))
  norm_num at h
  exact h.add_const (w * p.H w)

/-- Differentiability in the scalar argument holds for every coupling. -/
theorem differentiable_F (w : ℝ) : Differentiable ℝ (p.F w) :=
  fun z ↦ (p.hasDerivAt_F w z).differentiableAt

private theorem deriv_pos (w : ℝ)
    (hB : 0 < 5 * p.B w - 3 * p.A w ^ 2 - 2)
    (hE : 0 < 3 * p.E w - 2 * p.D w ^ 2 - 1)
    (hC : 0 < p.C w - p.G w ^ 2) (z : ℝ) : 0 < deriv (p.F w) z := by
  calc
    0 < 4 * z ^ 6 +
        (3 * (z + p.A w) ^ 2 + (5 * p.B w - 3 * p.A w ^ 2 - 2)) * z ^ 4 +
        (2 * (z + p.D w) ^ 2 + (3 * p.E w - 2 * p.D w ^ 2 - 1)) * z ^ 2 +
        (z + p.G w) ^ 2 + (p.C w - p.G w ^ 2) := by positivity
    _ = deriv (p.F w) z := by rw [(p.hasDerivAt_F w z).deriv]; ring

/-- Strict positivity holds simultaneously for all real arguments near zero coupling. -/
theorem eventually_deriv_pos : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ z, 0 < deriv (p.F w) z := by
  have hB : ContinuousAt (fun w ↦ 5 * p.B w - 3 * p.A w ^ 2 - 2) 0 :=
    ((continuousAt_const.mul p.contB).sub
      (continuousAt_const.mul (p.contA.pow 2))).sub continuousAt_const
  have hE : ContinuousAt (fun w ↦ 3 * p.E w - 2 * p.D w ^ 2 - 1) 0 :=
    ((continuousAt_const.mul p.contE).sub
      (continuousAt_const.mul (p.contD.pow 2))).sub continuousAt_const
  have hC : ContinuousAt (fun w ↦ p.C w - p.G w ^ 2) 0 := p.contC.sub (p.contG.pow 2)
  filter_upwards [continuousAt_const.eventually_lt hB (show 0 < _ by norm_num [p.B0, p.A0]),
    continuousAt_const.eventually_lt hE (show 0 < _ by norm_num [p.E0, p.D0]),
    continuousAt_const.eventually_lt hC (show 0 < _ by norm_num [p.C0, p.G0])]
    with w hwB hwE hwC using p.deriv_pos w hwB hwE hwC

/-- For sufficiently small positive coupling the polynomial is strictly increasing. -/
theorem eventually_strictMono : ∀ᶠ w in 𝓝[>] (0 : ℝ), StrictMono (p.F w) :=
  (p.eventually_deriv_pos.filter_mono nhdsWithin_le_nhds).mono
    fun _ hw ↦ strictMono_of_deriv_pos hw

private theorem eventually_pos_one : ∀ᶠ w in 𝓝 (0 : ℝ), 0 < p.F w 1 := by
  have h : ContinuousAt (fun w ↦ p.F w 1) 0 := by
    simp only [F, one_pow, mul_one]
    exact ((((((continuousAt_const.add p.contA).add p.contB).add p.contD).add
      p.contE).add p.contG).add p.contC).add (continuousAt_id.mul p.contH)
  exact continuousAt_const.eventually_lt h (by
    norm_num [F, p.A0, p.B0, p.D0, p.E0, p.G0, p.C0])

/-- For all sufficiently small positive `w`, there is exactly one positive root.
Its derivative in `z` is strictly positive. -/
theorem eventually_unique_root :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∃ z : ℝ, 0 < z ∧ p.F w z = 0 ∧ 0 < deriv (p.F w) z ∧
      ∀ y : ℝ, 0 < y → p.F w y = 0 → y = z := by
  have hH : ∀ᶠ w in 𝓝 (0 : ℝ), p.H w < 0 :=
    p.contH.eventually_lt continuousAt_const (by norm_num [p.H0])
  filter_upwards [self_mem_nhdsWithin, hH.filter_mono nhdsWithin_le_nhds,
    p.eventually_pos_one.filter_mono nhdsWithin_le_nhds,
    p.eventually_deriv_pos.filter_mono nhdsWithin_le_nhds] with w (hw : 0 < w) hn hp hd
  have h₀ : p.F w 0 < 0 := by simpa [F] using mul_neg_of_pos_of_neg hw hn
  obtain ⟨z, hz, hroot⟩ := intermediate_value_Ioo zero_le_one
    (p.differentiable_F w).continuous.continuousOn (show 0 ∈ Set.Ioo _ _ from ⟨h₀, hp⟩)
  exact ⟨z, hz.1, hroot, hd z, fun _ _ hy ↦
    (strictMono_of_deriv_pos hd).injective (hy.trans hroot.symm)⟩

end Coefficients

end

end SKEFTHawking.ADW.SimplicialScalarRoot
