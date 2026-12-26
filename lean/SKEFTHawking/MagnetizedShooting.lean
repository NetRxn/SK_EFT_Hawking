import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Tactic

/-!
# A conditional nearby matching criterion for issue 258

The three inputs shift the initial circumference, magnetic parameter and charge-to-mass ratio.
The output is the physical circumference radius and the two signed normal fields at the cut.
The centre and preconditioner are fixed exact rationals. The criterion assumes a centre
bound, differentiability and a uniform derivative bound for the continuum map. This file
does not prove them.
-/

noncomputable section

open Metric
open scoped Matrix NNReal

namespace SKEFTHawking.MagnetizedCore

abbrev Triple := Fin 3 → ℝ

def cutTarget : Triple := ![Real.sqrt 15 / 2, -4 * Real.sqrt 15 / 45, 0]

def boxCentre : Triple := ![-0.0012801720311392839, -0.00023012459579167387,
  -0.00012242223634395012]

def boxRadius : ℝ := 1 / 100000

/-- Matching the three cut observables suffices for the induced metric and the normal
Maxwell covector after a time/axial rescaling and a constant angular frame shift.
The coefficient of the angular tangent `w` is one, preserving its period. -/
theorem cut_forms_match (N ℓ D β e B N' ℓ' D' β' e' B' : ℝ)
    (hN : 0 < N) (hD : 0 < D) (hℓ : ℓ = ℓ') (he : e = e') (hB : B = B')
    (u w z : ℝ) :
    let U := N' / N * u
    let W := w + (β' - β * N' / N) * u
    let Z := D' / D * z
    (-(N * U) ^ 2 + (ℓ * (W + β * U)) ^ 2 + (D * Z) ^ 2 =
      -(N' * u) ^ 2 + (ℓ' * (w + β' * u)) ^ 2 + (D' * z) ^ 2) ∧
    (e * N * U + B * ℓ * (W + β * U) = e' * N' * u + B' * ℓ' * (w + β' * u)) := by
  subst ℓ'
  subst e'
  subst B'
  dsimp
  constructor <;> field_simp [hN.ne', hD.ne'] <;> ring

/-- The sup metric on triples makes this closed ball precisely the three-input box. -/
def inputBox := closedBall boxCentre boxRadius

theorem mem_inputBox_iff (p : Triple) :
    p ∈ inputBox ↔ ∀ i, |p i - boxCentre i| ≤ boxRadius := by
  simpa [inputBox, mem_closedBall, Real.dist_eq] using
    (dist_pi_le_iff (by norm_num [boxRadius] : 0 ≤ boxRadius) (f := p) (g := boxCentre))

def preconditioner : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0.516352581389617, -0.001173894843206818, 0.00034459491152901995;
     0.030143404481706604, 0.969915000748371, 2.1630675863568403;
     0.12265963995161441, -0.6962870024239863, -0.40411008691957234]

theorem preconditioner_det_pos : 0 < preconditioner.det := by
  have expand (a b c d e f g h i : ℝ) :
      (!![a,b,c; d,e,f; g,h,i]).det =
        a*e*i - a*f*h - b*d*i + b*f*g + c*d*h - c*e*g := Matrix.det_fin_three _
  rw [preconditioner, expand]
  norm_num

def shootingStep (cut : Triple → Triple) (p : Triple) : Triple :=
  p - preconditioner *ᵥ (cut p - cutTarget)

theorem shooting_fixed_iff (cut : Triple → Triple) (p : Triple) :
    shootingStep cut p = p ↔ cut p = cutTarget := by
  rw [shootingStep, sub_eq_self]
  constructor
  · intro h
    by_contra hn
    exact preconditioner_det_pos.ne' (Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨_, sub_ne_zero.mpr hn, h⟩)
  · rintro h
    simp [h]

/-- An absolute continuum error of at most 1.55 × 10⁻⁶ in each of the three centre
observables pays for half the input box after preconditioning. -/
theorem centre_budget_of_observable_bounds (cut : Triple → Triple)
    (h : ∀ i, |cut boxCentre i - cutTarget i| ≤ 0.00000155) :
    dist (shootingStep cut boxCentre) boxCentre ≤ boxRadius / 2 := by
  let r := cut boxCentre - cutTarget
  have hb (i : Fin 3) : -(0.00000155 : ℝ) ≤ r i ∧ r i ≤ 0.00000155 := abs_le.mp (h i)
  apply (dist_pi_le_iff (by norm_num [boxRadius])).mpr
  intro i
  change |boxCentre i - (preconditioner *ᵥ r) i - boxCentre i| ≤ boxRadius / 2
  rw [show boxCentre i - (preconditioner *ᵥ r) i - boxCentre i = -((preconditioner *ᵥ r) i)
    by abel, abs_neg, abs_le]
  have row (a b c : ℝ) : dotProduct ![a,b,c] r = a * r 0 + b * r 1 + c * r 2 := by
    rw [dotProduct, Fin.sum_univ_three]
    rfl
  change -(boxRadius / 2) ≤ dotProduct (preconditioner i) r ∧
    dotProduct (preconditioner i) r ≤ boxRadius / 2
  unfold preconditioner
  fin_cases i <;> erw [row] <;>
    constructor <;> dsimp [boxRadius] <;>
    linarith only [(hb 0).1, (hb 0).2, (hb 1).1, (hb 1).2, (hb 2).1, (hb 2).2]

/-- A continuum centre-error budget and uniform derivative bound imply an exact cut in the box.
The derivative is for the preconditioned update in the sup norm. -/
theorem exists_cut_of_derivative_bounds (cut : Triple → Triple) (q : ℝ≥0)
    (hq : q < 1)
    (hcentre : dist (shootingStep cut boxCentre) boxCentre ≤ (1 - (q : ℝ)) * boxRadius)
    (hderiv : ∀ p ∈ inputBox, DifferentiableAt ℝ (shootingStep cut) p)
    (hbound : ∀ p ∈ inputBox, ‖fderiv ℝ (shootingStep cut) p‖₊ ≤ q) :
    ∃ p ∈ inputBox, cut p = cutTarget := by
  have hc : boxCentre ∈ inputBox := mem_closedBall_self (by norm_num [boxRadius])
  have hLip : LipschitzOnWith q (shootingStep cut) inputBox :=
    (convex_closedBall boxCentre boxRadius).lipschitzOnWith_of_nnNorm_fderiv_le hderiv hbound
  have hmaps : Set.MapsTo (shootingStep cut) inputBox inputBox := by
    intro p hp
    apply le_trans (dist_triangle _ (shootingStep cut boxCentre) _)
    have h := hLip.dist_le_mul p hp boxCentre hc
    have hd : dist p boxCentre ≤ boxRadius := hp
    linarith [mul_le_mul_of_nonneg_left hd q.coe_nonneg]
  have hcon : ContractingWith q (hmaps.restrict (shootingStep cut) inputBox inputBox) :=
    ⟨hq, LipschitzWith.of_dist_le_mul fun p p' ↦ hLip.dist_le_mul _ p.2 _ p'.2⟩
  obtain ⟨p, hp, hfix, _⟩ := hcon.exists_fixedPoint' isClosed_closedBall.isComplete
    hmaps hc (edist_ne_top _ _)
  exact ⟨p, hp, (shooting_fixed_iff cut p).mp hfix⟩

end SKEFTHawking.MagnetizedCore
