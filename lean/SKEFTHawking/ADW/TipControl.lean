import SKEFTHawking.ADW.SharedPlane

/-!
# A finite control with an omitted site

Use the sum of complete site products away from one designated site as
the degree-eight interaction. Its exponential alone misses that site. One
insertion there completes the top word. This is a check of the hypotheses
for a graded action, with no claim that a simplicial action has this form.
-/
namespace SKEFTHawking.ADW.StrictTip
open FiniteGrassmannCoframe FiniteGrassmannDiracBerezin FiniteGrassmannEvaluation
open GaussianGrassmannAuxiliary SharedPlane SimplicialSelection
open scoped IsMulCommutative
noncomputable section
variable {L : Torus}

theorem tip_grade (x : Site L) : probe {x} ∈ grade L 8 := by
  rw [probe, Finset.prod_singleton]
  have h := weighted_product_grade L Finset.univ
    (fun i : Fin 4 ↦ rowFactor L (x,i) (Pi.basisFun ℂ (Fermion L) (x,i))) (fun _ ↦ 1)
    (fun i _ ↦ rowFactor_grade _ _ _)
  simpa [localWord] using h

/-- Sum of degree-eight site words off the selected site. -/
def away (x : Site L) : Grassmann L :=
  (bilinearAlgebra L).val (∑ y ∈ ({x}ᶜ : Finset (Site L)), localWord y)

theorem away_grade (x : Site L) : away x ∈ grade L 8 := by
  rw [away, map_sum]
  exact Submodule.sum_mem _ fun y _ ↦ by
    simpa only [probe, Finset.prod_singleton] using tip_grade y

private theorem away_power (x : Site L) (s : Finset (Site L)) (hs : s = {x}ᶜ) :
    away x ^ s.card = (s.card.factorial : ℂ) • probe s := by
  classical
  let xs := s.toList.map localWord
  have hx : ∀ a ∈ xs, a ^ 2 = 0 := by
    intro a ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
    exact local_sq y
  have h : (∑ y ∈ s, localWord y) ^ s.card =
      (s.card.factorial : bilinearAlgebra L) * ∏ y ∈ s, localWord y := by
    simpa [xs] using (squareZero_list_sum_top xs hx).1
  rw [away, ← hs, ← map_pow, h, map_mul, map_natCast, probe, Algebra.smul_def, map_natCast]

/-- The uninserted and single-tip numerators at zero source are exactly zero and one. -/
theorem away_control (x : Site L) :
    let s := ({x}ᶜ : Finset (Site L))
    berezin L (nilExp s.card (away x)) = 0 ∧
    berezin L (probe {x} * nilExp s.card (away x)) = 1 := by
  intro s
  have hc : s.card + 1 = volume L := by
    simpa [s, volume, Nat.add_comm] using Finset.card_add_card_compl ({x} : Finset (Site L))
  have hg (k : ℕ) := SetLike.pow_mem_graded k (away_grade x)
  simp only [smul_eq_mul] at hg
  constructor
  · rw [nilExp, map_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [map_smul, berezin_grade_zero L (hg k) (by have := Finset.mem_range.mp hk; omega),
      smul_zero]
  · rw [nilExp, Finset.mul_sum, map_sum, Finset.sum_eq_single_of_mem s.card (by simp)]
    · rw [mul_smul_comm, away_power x s rfl, mul_smul_comm, map_smul, map_smul,
        inv_smul_smul₀ (by exact_mod_cast Nat.factorial_ne_zero s.card :
          (s.card.factorial : ℂ) ≠ 0)]
      change berezin L (probe {x} * probe {x}ᶜ) = 1
      rw [complementary, full, berezin_top]
    · intro k hk hne
      rw [mul_smul_comm, map_smul, berezin_grade_zero L
        (SetLike.mul_mem_graded (tip_grade x) (hg k)) (by omega), smul_zero]

end
end SKEFTHawking.ADW.StrictTip
