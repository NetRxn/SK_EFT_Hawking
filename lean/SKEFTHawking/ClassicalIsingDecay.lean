/-
Decay of correlations for the classical Ising model on bounded-degree
graphs at high temperature, with constants that do not depend on the
number of sites.

Original to this repository. Built on the nearest-neighbour Gibbs
specification and Dobrushin covariance bound in
`SKEFTHawking.MarkovSemigroups` (ported from upstream; see
`docs/references/lattice-gauge-dobrushin/README.md`).

Scope: finite graphs, zero external field, coupling `K = β J ≥ 0` with
`Δ * (1 - exp (-4 K)) < 1` where `Δ` bounds the degree. This is the
high-temperature uniqueness regime. Nothing is claimed near or below the
critical temperature.
-/

import Mathlib
import SKEFTHawking.MarkovSemigroups.NearestNeighbor.CovarianceDecay

namespace SKEFTHawking.ClassicalIsing

open SKEFTHawking.MarkovSemigroups TensorGibbs MeasureTheory

noncomputable section

/-- The spin value `±1` of a Boolean spin. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

theorem abs_spin (b : Bool) : |spin b| = 1 := by cases b <;> simp [spin]

/-- Ising pair weight. Each ordered adjacent pair carries `exp (K/2 · s s')`,
so each undirected edge carries `exp (K · s s')`. -/
def isingWeight (K : ℝ) : NNBoltzmannWeight Bool where
  w s s' := Real.exp (K / 2 * (spin s * spin s'))
  w_pos _ _ := Real.exp_pos _
  w_symm s s' := by rw [mul_comm (spin s)]

/-- The total weight of a configuration is the Boltzmann factor of the Ising
energy, written as a sum over ordered adjacent pairs. -/
theorem isingWeight_condWeight_univ {I : Type*} [Fintype I] [DecidableEq I]
    (adj : I → I → Prop) [DecidableRel adj] (K : ℝ) (σ : I → Bool) :
    condWeight adj (isingWeight K) Finset.univ σ =
      Real.exp (K / 2 * ∑ p ∈ adjPairs adj, spin (σ p.1) * spin (σ p.2)) := by
  unfold condWeight adjPairsTouching
  simp only [Finset.mem_univ, true_or, Finset.filter_true, isingWeight]
  rw [← Real.exp_sum, Finset.mul_sum]

theorem isingWeight_oscillation_le (K : ℝ) (hK : 0 ≤ K) :
    weightOscillation (isingWeight K) ≤ K := by
  unfold weightOscillation
  refine ciSup_le fun s₁ => ciSup_le fun s₂ => ciSup_le fun s₃ => ?_
  simp only [isingWeight]
  rw [← Real.exp_sub, Real.log_exp]
  cases s₁ <;> cases s₂ <;> cases s₃ <;> norm_num [spin, abs_of_nonneg hK] <;>
    first
      | exact hK
      | (rw [abs_le]; constructor <;> linarith)

theorem isingWeight_influence_le (K : ℝ) (hK : 0 ≤ K) :
    influenceBoundTensor (isingWeight K) ≤ 1 - Real.exp (-4 * K) := by
  unfold influenceBoundTensor
  have := isingWeight_oscillation_le K hK
  have : Real.exp (-4 * K) ≤ Real.exp (-4 * weightOscillation (isingWeight K)) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

/-- The Dobrushin constant of the Ising model with degree bound `Δ`. -/
def isingAlpha (Δ : ℕ) (K : ℝ) : ℝ := (Δ : ℝ) * (1 - Real.exp (-4 * K))

/-- The finite-volume Ising Gibbs measure on a graph. -/
def isingMeasure {I : Type*} [Fintype I] [DecidableEq I] (G : SimpleGraph I)
    [DecidableRel G.Adj] (K : ℝ) : Measure (I → Bool) :=
  gibbsMeasure G.Adj (isingWeight K)

instance {I : Type*} [Fintype I] [DecidableEq I] (G : SimpleGraph I)
    [DecidableRel G.Adj] (K : ℝ) : IsProbabilityMeasure (isingMeasure G K) :=
  gibbsMeasure_isProbabilityMeasure _ _

/-- Expectations under the Ising measure are normalised Boltzmann sums. The
exponent is `K/2` times the sum of `s s'` over ordered adjacent pairs; a simple
graph lists each edge in both orientations, so this is `K` times the sum over
edges. -/
theorem integral_isingMeasure {I : Type*} [Fintype I] [DecidableEq I] (G : SimpleGraph I)
    [DecidableRel G.Adj] (K : ℝ) (F : (I → Bool) → ℝ) :
    ∫ σ, F σ ∂(isingMeasure G K) =
      (∑ σ : I → Bool,
          Real.exp (K / 2 * ∑ p ∈ adjPairs G.Adj, spin (σ p.1) * spin (σ p.2)) * F σ) /
        ∑ σ : I → Bool,
          Real.exp (K / 2 * ∑ p ∈ adjPairs G.Adj, spin (σ p.1) * spin (σ p.2)) := by
  unfold isingMeasure
  rw [integral_gibbsMeasure]
  simp_rw [isingWeight_condWeight_univ]

/-- **High-temperature decay of Ising spin correlations, uniform in the
graph.** For every finite connected graph with all degrees at most `Δ`, and
every coupling `K ≥ 0` with `Δ * (1 - exp (-4 K)) < 1`, the spin-spin
covariance between sites `i` and `j` is at most `2 α ^ dist(i,j) / (1 - α)`
with `α = Δ * (1 - exp (-4 K))`. The constants depend on `Δ` and `K` only.
The window comes from a crude single-site influence bound and is not optimal.
At distance zero the bound exceeds the trivial one. -/
theorem ising_spin_covariance_decay {I : Type*} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (hG : G.Connected)
    (Δ : ℕ) (hΔ : ∀ x, G.degree x ≤ Δ)
    (K : ℝ) (hK : 0 ≤ K) (hwin : isingAlpha Δ K < 1) (i j : I) :
    |∫ σ, spin (σ i) * spin (σ j) ∂(isingMeasure G K) -
        (∫ σ, spin (σ i) ∂(isingMeasure G K)) * (∫ σ, spin (σ j) ∂(isingMeasure G K))| ≤
      2 * isingAlpha Δ K ^ G.dist i j / (1 - isingAlpha Δ K) := by
  set W := isingWeight K
  set α₀ : ℝ := (Δ : ℝ) * influenceBoundTensor W with hα₀
  have hα₀_nn : 0 ≤ α₀ := mul_nonneg (Nat.cast_nonneg _) (influenceBoundTensor_nonneg W)
  have hα₀_le : α₀ ≤ isingAlpha Δ K :=
    mul_le_mul_of_nonneg_left (isingWeight_influence_le K hK) (Nat.cast_nonneg _)
  have hDeg : ∀ x : I,
      (Finset.univ.filter (fun y => G.Adj x y ∨ G.Adj y x)).card ≤ Δ := by
    intro x
    have : (Finset.univ.filter (fun y => G.Adj x y ∨ G.Adj y x)) = G.neighborFinset x := by
      ext y; simp [G.adj_comm y x]
    rw [this]; exact hΔ x
  have h := covariance_decay G.Adj W Δ hDeg (lt_of_le_of_lt hα₀_le hwin)
    G.dist (fun x => SimpleGraph.dist_self) (fun x y z => hG.dist_triangle)
    (fun u v huv => by
      have hadj : G.Adj u v := huv.elim id fun h => h.symm
      exact (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le)
    (fun σ => spin (σ i)) (fun σ => spin (σ j)) 1 1
    (fun σ => (abs_spin _).le) (fun σ => (abs_spin _).le) {i} {j}
    (fun σ τ h => by rw [h i (Finset.mem_singleton_self i)])
    (fun σ τ h => by rw [h j (Finset.mem_singleton_self j)])
  simp only [Finset.sum_singleton, mul_one] at h
  refine h.trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [SimpleGraph.dist_comm]
  exact div_le_div₀ (pow_nonneg (hα₀_nn.trans hα₀_le) _)
    (pow_le_pow_left₀ hα₀_nn hα₀_le _) (by linarith) (by linarith)

/-- The window in terms of the coupling: `K < log (Δ / (Δ - 1)) / 4`. -/
theorem isingAlpha_lt_one_of_lt (Δ : ℕ) (hΔ : 2 ≤ Δ) (K : ℝ)
    (hK : K < Real.log ((Δ : ℝ) / ((Δ : ℝ) - 1)) / 4) : isingAlpha Δ K < 1 := by
  have hΔ' : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hpos : (0 : ℝ) < (Δ : ℝ) - 1 := by linarith
  have h1 : Real.exp (4 * K) < (Δ : ℝ) / ((Δ : ℝ) - 1) := by
    rw [← Real.exp_log (div_pos (by linarith) hpos)]
    exact Real.exp_lt_exp.mpr (by linarith)
  have h2 : ((Δ : ℝ) - 1) / (Δ : ℝ) < Real.exp (-4 * K) := by
    have : Real.exp (-4 * K) = (Real.exp (4 * K))⁻¹ := by rw [← Real.exp_neg]; ring_nf
    rw [this, lt_inv_comm₀ (div_pos hpos (by linarith)) (Real.exp_pos _), inv_div]
    exact h1
  unfold isingAlpha
  rw [div_lt_iff₀ (by linarith)] at h2
  nlinarith

end

end SKEFTHawking.ClassicalIsing
