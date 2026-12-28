module

public import SKEFTHawking.MagnetizedTorus.MaxwellCurrent

/-!
# A whole-half-plane linear problem from a bounded numerical mesh

This continuation sets k=1 and the source to zero off the finite mesh. It defines a
transmission problem for the frozen Maxwell equation. The archived finite-radius Robin
problem and a matched exterior Einstein–Maxwell metric have distinct boundary data.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace SKEFTHawking.MagnetizedTorus.FrozenMesh
open MaxwellExterior MaxwellCurrent

/-- Flat coefficient beyond the represented mesh. -/
def extendCoeff (s : Set Plane) [DecidablePred (· ∈ s)] (k : Plane → ℝ) :=
  s.piecewise k (fun _ ↦ 1)

theorem coeff_bounds (s : Set Plane) [DecidablePred (· ∈ s)] (k : Plane → ℝ)
    {c K : ℝ} (hk : ∀ p ∈ s, c ≤ k p ∧ k p ≤ K) (p : Plane) :
    min c 1 ≤ extendCoeff s k p ∧ extendCoeff s k p ≤ max K 1 := by
  by_cases hp : p ∈ s
  · simpa only [extendCoeff, Set.piecewise, if_pos hp] using
      And.intro ((min_le_left c 1).trans (hk p hp).1) ((hk p hp).2.trans (le_max_left K 1))
  · simpa only [extendCoeff, Set.piecewise, if_neg hp] using And.intro (min_le_right c 1) (le_max_right K 1)

/-- Bounded measurable mesh current with the indicated zero extension is a valid
physical source on the exterior energy space. -/
theorem source_mem {s : Set Plane} (hs : IsCompact s) (J : Plane → ℝ) (hm : Measurable J)
    {D : ℝ} (hD : ∀ p ∈ s, ‖J p‖ ≤ D) :
    MemLp (weighted (s.indicator J)) 2 μ := by
  have hcontinuous : Continuous (fun p : Plane ↦ p.1 * Real.sqrt p.1) :=
    continuous_fst.mul continuous_fst.sqrt
  obtain ⟨H, hH⟩ := hs.exists_bound_of_continuousOn hcontinuous.continuousOn
  have hc : HasCompactSupport (weighted (s.indicator J)) := HasCompactSupport.intro' hs hs.isClosed
    (fun p hp ↦ by simp [weighted, hp])
  apply hc.memLp_of_bound (hcontinuous.measurable.mul (hm.indicator hs.measurableSet)).aestronglyMeasurable
    (|H| * |D|)
  apply Eventually.of_forall
  intro p
  by_cases hp : p ∈ s
  · rw [weighted, norm_mul, indicator_of_mem hp]
    exact mul_le_mul ((hH p hp).trans (le_abs_self _)) ((hD p hp).trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _)
  · simp [weighted, hp, mul_nonneg (abs_nonneg H) (abs_nonneg D)]

/-- With an explicit flat continuation, finite mesh inequalities and a bounded measured
source suffice for a unique field on the whole energy space. -/
theorem existsUnique_flatExtension {s : Set Plane} [DecidablePred (· ∈ s)] (hs : IsCompact s)
    (k J : Plane → ℝ) (hkm : Measurable k) (hJm : Measurable J) {c K D : ℝ}
    (hc : 0 < c) (hk : ∀ p ∈ s, c ≤ k p ∧ k p ≤ K) (hJ : ∀ p ∈ s, ‖J p‖ ≤ D) :
    ∃ hcoeff : MemLp (extendCoeff s k) ⊤ μ, ∃! u : energySpace, ∀ v : energySpace,
      form (extendCoeff s k) hcoeff u v = load (s.indicator J) (source_mem hs J hJm hJ) v := by
  have hpos : 0 < min c 1 := lt_min hc zero_lt_one
  have he := coeff_bounds s k hk
  have hm : Measurable (extendCoeff s k) := hkm.piecewise hs.measurableSet measurable_const
  have hcoeff : MemLp (extendCoeff s k) ⊤ μ := memLp_top_of_bound hm.aestronglyMeasurable (max K 1)
    (Eventually.of_forall (fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hpos.trans_le (he p).1)]
      exact (he p).2))
  exact ⟨hcoeff, existsUnique _ hcoeff hpos (Eventually.of_forall fun p ↦ (he p).1) _⟩

end SKEFTHawking.MagnetizedTorus.FrozenMesh
