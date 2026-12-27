import Mathlib
import SKEFTHawking.MarkovSemigroups.NearestNeighbor.CovarianceDecay
import SKEFTHawking.ClassicalIsingDecay

/-!
# Distant conditioning barely moves a local marginal

For a nearest-neighbour finite-spin model on a finite graph under Dobrushin's
condition, fixing the spins on a set `N` of sites changes the probability of
any event at a site `y` by at most `∑ x ∈ N, α ^ d y x / (1 - α)`.

Consequence: the marginal at `y` is insensitive, up to that error, to the values
of the spins fixed on `N`. This is the input a certified local computation of
marginals needs; the comparison of two boundary conditions (twice the bound) and
the Markov property are not formalised here. If every site of `N` is at distance at least `r`
from `y`, the error is at most `|N| α ^ r / (1 - α)`, which is small once
`|N| α ^ r` is small. On graphs whose spheres grow like `g ^ r` this needs
`g α < 1`; on graphs of polynomial growth any `α < 1` suffices.

Scope: the Dobrushin uniqueness regime only. The bound is in total variation
of a single-site marginal, with the conditioning set entering through a sum.
-/

namespace SKEFTHawking.MarkovSemigroups

open MeasureTheory CovarianceBoundMultisite

noncomputable section

namespace TensorGibbs

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {S : Type*} [Fintype S] [DecidableEq S]
  [MeasurableSpace S] [MeasurableSingletonClass S]
variable (adj : I → I → Prop) [DecidableRel adj]

/-- Every configuration has positive probability. -/
theorem gibbsMeasure_singleton_pos [Inhabited S] (W : NNBoltzmannWeight S) (σ : I → S) :
    0 < (gibbsMeasure adj W {σ}).toReal := by
  have h : (gibbsMeasure adj W {σ}).toReal =
      ∫ τ, ({σ} : Set (I → S)).indicator (1 : (I → S) → ℝ) τ ∂(gibbsMeasure adj W) :=
    (integral_indicator_one (measurableSet_singleton σ)).symm
  rw [h, integral_gibbsMeasure]
  refine div_pos ?_ (Finset.sum_pos (fun τ _ => condWeight_pos adj W _ τ) Finset.univ_nonempty)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun τ => condWeight adj W Finset.univ τ *
      ({σ} : Set (I → S)).indicator (1 : (I → S) → ℝ) τ)
    (fun τ _ => mul_nonneg (condWeight_pos adj W _ τ).le
      (Set.indicator_nonneg (fun _ _ => zero_le_one) τ)) (Finset.mem_univ σ))
  simpa using condWeight_pos adj W Finset.univ σ

/-- Every assignment of spins on a finite set of sites has positive probability. -/
theorem gibbsMeasure_multiFiber_ne_zero [Inhabited S] (W : NNBoltzmannWeight S)
    (N : Finset I) (a : I → S) :
    gibbsMeasure adj W (multiFiber N a) ≠ 0 := by
  have hsub : ({a} : Set (I → S)) ⊆ multiFiber N a := by
    intro σ hσ
    rw [Set.mem_singleton_iff.mp hσ]
    exact fun w _ => rfl
  have hpos := gibbsMeasure_singleton_pos adj W a
  have hne : gibbsMeasure adj W {a} ≠ 0 := fun h => by simp [h] at hpos
  exact fun h => hne (measure_mono_null hsub h)

/-- The Gibbs measure conditioned on the spins in `N` taking the values `a`. -/
instance isProbabilityMeasure_cond [Inhabited S] (W : NNBoltzmannWeight S)
    (N : Finset I) (a : I → S) :
    IsProbabilityMeasure (condFiniteSupportMeasure (gibbsMeasure adj W) N a) :=
  isProbabilityMeasure_condFiniteSupportMeasure _ N a
    (gibbsMeasure_multiFiber_ne_zero adj W N a) (measure_ne_top _ _)

omit [MeasurableSingletonClass S] in
/-- The conditioned measure is the usual conditional probability. -/
theorem cond_apply [Inhabited S] (W : NNBoltzmannWeight S) (N : Finset I) (a : I → S)
    (A : Set (I → S)) (hA : MeasurableSet A) :
    condFiniteSupportMeasure (gibbsMeasure adj W) N a A =
      (gibbsMeasure adj W (multiFiber N a))⁻¹ * gibbsMeasure adj W (A ∩ multiFiber N a) := by
  simp [condFiniteSupportMeasure, Measure.restrict_apply hA]

/-- **Conditioning on distant spins barely moves a site marginal.** Under the
hypotheses of `covariance_decay`, for every set `N` of sites, every assignment
`a` on it, every site `y` and every event `B` for the spin at `y`,
`|P(σ_y ∈ B | σ = a on N) − P(σ_y ∈ B)| ≤ ∑ x ∈ N, α ^ d y x / (1 − α)`
with `α = maxDeg * influenceBoundTensor W`. -/
theorem conditioning_decay [Inhabited S] (W : NNBoltzmannWeight S) (maxDeg : ℕ)
    (hDeg : ∀ x : I,
      (Finset.univ.filter (fun y => adj x y ∨ adj y x)).card ≤ maxDeg)
    (hSmall : (maxDeg : ℝ) * influenceBoundTensor W < 1)
    (d : I → I → ℕ) (h_refl : ∀ x, d x x = 0)
    (h_triangle : ∀ x y z, d x y ≤ d x z + d z y)
    (h_adj : ∀ u v, adj u v ∨ adj v u → d u v ≤ 1)
    (N : Finset I) (a : I → S) (y : I) (B : Set S) :
    |(condFiniteSupportMeasure (gibbsMeasure adj W) N a ((fun σ => σ y) ⁻¹' B)).toReal -
        (gibbsMeasure adj W ((fun σ => σ y) ⁻¹' B)).toReal| ≤
      ∑ x ∈ N, ((maxDeg : ℝ) * influenceBoundTensor W) ^ d y x /
        (1 - (maxDeg : ℝ) * influenceBoundTensor W) := by
  set γ := tensorGibbsSpec adj W
  set μ := gibbsMeasure adj W
  have hinfl0 : ∀ u v, ¬(adj u v ∨ adj v u) → influenceCoeff γ u v = 0 := by
    intro u v h
    have hle := influenceCoeff_le_indicator adj W u v
    rw [ite_eq_right h] at hle
    exact le_antisymm hle (influenceCoeff_nonneg γ u v)
  have hfinsupp : ∀ z, (Function.support (influenceCoeff γ z ·)).Finite :=
    fun z => Set.toFinite _
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  have htv := condFiniteSupportMeasure_marginalTvDist_nn_dist_bound γ
    (tensorGibbsSpec_dobrushin_condition adj W maxDeg hDeg hSmall) μ
    (gibbsMeasure_isGibbs adj W) N a (gibbsMeasure_multiFiber_ne_zero adj W N a) y
    d h_refl h_triangle
    (fun u v huv => hinfl0 u v fun h => absurd (h_adj u v h) (by omega))
    hfinsupp
    (fun z B hB σ τ hag =>
      condDist_cylinder_eq_of_agree_on_zero_influence γ z B hB σ τ fun w hw =>
        hag w ((hfinsupp z).mem_toFinset.mpr (Function.mem_support.mpr hw)))
  have hset := abs_toReal_sub_le_tvDist
    (marginalAtSite (condFiniteSupportMeasure μ N a) y) (marginalAtSite μ y) B hB
  have hmeas : Measurable (fun σ : I → S => σ y) := measurable_pi_apply y
  simp only [marginalAtSite, Measure.map_apply hmeas hB] at hset
  exact hset.trans htv

/-- If every conditioned site is at distance at least `r` from `y`, the effect
of the conditioning is at most `|N| α ^ r / (1 − α)`. -/
theorem conditioning_decay_of_far [Inhabited S] (W : NNBoltzmannWeight S) (maxDeg : ℕ)
    (hDeg : ∀ x : I,
      (Finset.univ.filter (fun y => adj x y ∨ adj y x)).card ≤ maxDeg)
    (hSmall : (maxDeg : ℝ) * influenceBoundTensor W < 1)
    (d : I → I → ℕ) (h_refl : ∀ x, d x x = 0)
    (h_triangle : ∀ x y z, d x y ≤ d x z + d z y)
    (h_adj : ∀ u v, adj u v ∨ adj v u → d u v ≤ 1)
    (N : Finset I) (a : I → S) (y : I) (B : Set S) (r : ℕ)
    (hfar : ∀ x ∈ N, r ≤ d y x) :
    |(condFiniteSupportMeasure (gibbsMeasure adj W) N a ((fun σ => σ y) ⁻¹' B)).toReal -
        (gibbsMeasure adj W ((fun σ => σ y) ⁻¹' B)).toReal| ≤
      (N.card : ℝ) * (((maxDeg : ℝ) * influenceBoundTensor W) ^ r /
        (1 - (maxDeg : ℝ) * influenceBoundTensor W)) := by
  have hα_nn : 0 ≤ (maxDeg : ℝ) * influenceBoundTensor W :=
    mul_nonneg (Nat.cast_nonneg _) (influenceBoundTensor_nonneg W)
  refine (conditioning_decay adj W maxDeg hDeg hSmall d h_refl h_triangle h_adj N a y B).trans ?_
  have hterm : ∀ x ∈ N,
      ((maxDeg : ℝ) * influenceBoundTensor W) ^ d y x /
          (1 - (maxDeg : ℝ) * influenceBoundTensor W) ≤
        ((maxDeg : ℝ) * influenceBoundTensor W) ^ r /
          (1 - (maxDeg : ℝ) * influenceBoundTensor W) := fun x hx =>
    div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one hα_nn hSmall.le (hfar x hx)) (by linarith)
  calc _ ≤ ∑ _x ∈ N, ((maxDeg : ℝ) * influenceBoundTensor W) ^ r /
          (1 - (maxDeg : ℝ) * influenceBoundTensor W) := Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end TensorGibbs

end

end SKEFTHawking.MarkovSemigroups

namespace SKEFTHawking.ClassicalIsing

open SKEFTHawking.MarkovSemigroups TensorGibbs MeasureTheory CovarianceBoundMultisite

noncomputable section

/-- **Ising: fixing spins at distance at least `r` moves a spin's law by at most
`|N| α ^ r / (1 − α)`.** For a finite connected graph of maximum degree `Δ` and
coupling `K ≥ 0` with `α = Δ (1 − exp (−4K)) < 1`, conditioning the zero-field
Ising measure on any assignment `a` of the spins in a set `N`, all at graph
distance at least `r` from `y`, changes the probability of any event for the
spin at `y` by at most `|N| α ^ r / (1 − α)`. -/
theorem ising_conditioning_decay {I : Type*} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (hG : G.Connected)
    (Δ : ℕ) (hΔ : ∀ x, G.degree x ≤ Δ)
    (K : ℝ) (hK : 0 ≤ K) (hwin : isingAlpha Δ K < 1)
    (N : Finset I) (a : I → Bool) (y : I) (B : Set Bool) (r : ℕ)
    (hfar : ∀ x ∈ N, r ≤ G.dist y x) :
    |(condFiniteSupportMeasure (isingMeasure G K) N a ((fun σ => σ y) ⁻¹' B)).toReal -
        (isingMeasure G K ((fun σ => σ y) ⁻¹' B)).toReal| ≤
      (N.card : ℝ) * (isingAlpha Δ K ^ r / (1 - isingAlpha Δ K)) := by
  set W := isingWeight K
  have hα₀_nn : 0 ≤ (Δ : ℝ) * influenceBoundTensor W :=
    mul_nonneg (Nat.cast_nonneg _) (influenceBoundTensor_nonneg W)
  have hα₀_le : (Δ : ℝ) * influenceBoundTensor W ≤ isingAlpha Δ K :=
    mul_le_mul_of_nonneg_left (isingWeight_influence_le K hK) (Nat.cast_nonneg _)
  have hDeg : ∀ x : I,
      (Finset.univ.filter (fun y => G.Adj x y ∨ G.Adj y x)).card ≤ Δ := by
    intro x
    have : (Finset.univ.filter (fun y => G.Adj x y ∨ G.Adj y x)) = G.neighborFinset x := by
      ext y; simp [G.adj_comm y x]
    rw [this]; exact hΔ x
  have h := conditioning_decay_of_far G.Adj W Δ hDeg (lt_of_le_of_lt hα₀_le hwin)
    G.dist (fun x => SimpleGraph.dist_self) (fun x y z => hG.dist_triangle)
    (fun u v huv => by
      have hadj : G.Adj u v := huv.elim id fun h => h.symm
      exact (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le)
    N a y B r hfar
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact div_le_div₀ (pow_nonneg (hα₀_nn.trans hα₀_le) _)
    (pow_le_pow_left₀ hα₀_nn hα₀_le _) (by linarith) (by linarith)

end

end SKEFTHawking.ClassicalIsing
