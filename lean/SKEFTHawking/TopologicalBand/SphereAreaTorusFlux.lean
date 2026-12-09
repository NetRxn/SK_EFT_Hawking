import SKEFTHawking.TopologicalBand.FiniteTorus

/-!
# Shared edge fluxes on the periodic grid

The two ordered triangles in each cell induce opposite orientations on their
shared diagonal. The remaining fluxes form forward differences on the torus.
When the local area changes have these boundary fluxes, their total sum is zero.
-/

namespace SKEFTHawking.TopologicalBand

open scoped BigOperators

/-- Two counterclockwise triangles per periodic cell have canceling diagonal
fluxes. Horizontal and vertical boundary fluxes then cancel by torus shifts. -/
theorem sum_oriented_triangle_flux_zero (n m : ℕ) [NeZero n] [NeZero m]
    (horizontal vertical diagonal : Torus n m → ℝ) :
    (∑ k, ((horizontal k + vertical (shift n m 0 k) - diagonal k) +
      (diagonal k - horizontal (shift n m 1 k) - vertical k))) = 0 := by
  calc
    _ = ∑ k, ((vertical (shift n m 0 k) - vertical k) -
        (horizontal (shift n m 1 k) - horizontal k)) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = 0 := by
      rw [Finset.sum_sub_distrib, sum_forwardDiff_eq_zero n m 0 vertical,
        sum_forwardDiff_eq_zero n m 1 horizontal, sub_zero]

/-- If each of two local triangle homotopies changes area by its oriented
boundary flux, matching directed edge traces conserve their total area. -/
theorem sum_triangle_patch_area_eq_of_shared_flux (n m : ℕ) [NeZero n] [NeZero m]
    (before₁ before₂ after₁ after₂ horizontal vertical diagonal : Torus n m → ℝ)
    (h₁ : ∀ k, after₁ k - before₁ k =
      horizontal k + vertical (shift n m 0 k) - diagonal k)
    (h₂ : ∀ k, after₂ k - before₂ k =
      diagonal k - horizontal (shift n m 1 k) - vertical k) :
    (∑ k, (after₁ k + after₂ k)) = ∑ k, (before₁ k + before₂ k) := by
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ k, ((after₁ k - before₁ k) + (after₂ k - before₂ k)) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = 0 := by
      simp_rw [h₁, h₂]
      exact sum_oriented_triangle_flux_zero n m horizontal vertical diagonal

end SKEFTHawking.TopologicalBand
