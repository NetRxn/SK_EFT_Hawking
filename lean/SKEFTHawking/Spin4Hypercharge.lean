import SKEFTHawking.Spin4CurvatureProbes

/-!
# Hypercharge and invariant closure of the fifteen visible states

In the specified five-mode catalogue the range of the hypercharge operator
is exactly the visible subspace. An independent symmetry commuting with it
preserves that subspace. In contrast, for every axis order the four plus six
source action has a charged-to-neutral matrix element, even after adding
operators that preserve the visible states. It therefore cannot both act in
this way and commute with catalogue hypercharge.

This is a compatibility test. It leaves open an enlarged internal symmetry
with charge-changing generators, and a separately supplied particle space.
-/

namespace SKEFTHawking.Spin10.Exterior
open ADW.Spin4VectorCarrier
noncomputable section

/-- The left-handed catalogue uses the convention Q = T₃ + Y. -/
def catalogueY : Module.End ℂ State where
  toFun v s := (hyperchargeY (label s) : ℂ) * v s
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

theorem neutral_iff (s : Blade) : (hyperchargeY (label s) : ℂ) = 0 ↔ s = empty := by
  rw [← singlet_iff]
  cases label s <;> norm_num [hyperchargeY] <;> decide

theorem catalogueY_range : LinearMap.range catalogueY = visible := by
  ext v
  rw [mem_visible]
  constructor
  · rintro ⟨w, rfl⟩
    change (hyperchargeY (label empty) : ℂ) * w empty = 0
    rw [(neutral_iff empty).mpr rfl, zero_mul]
  intro h
  refine ⟨fun s ↦ v s / (hyperchargeY (label s) : ℂ), ?_⟩
  funext s
  change (hyperchargeY (label s) : ℂ) * (v s / (hyperchargeY (label s) : ℂ)) = v s
  by_cases he : s = empty
  · subst s; rw [h, zero_div, mul_zero]
  · exact mul_div_cancel₀ _ (mt (neutral_iff s).mp he)

theorem visible_of_commute {A : Module.End ℂ State} (h : Commute A catalogueY)
    (v : State) (hv : v ∈ visible) : A v ∈ visible := by
  rw [← catalogueY_range] at hv ⊢
  obtain ⟨w,rfl⟩ := hv
  exact ⟨A w, DFunLike.congr_fun h.eq.symm w⟩

/-- A family that commutes with the catalogue charge admits a proper invariant
subspace containing all visible states. No unitarity or skewness is needed. -/
theorem commuting_countermodel {I : Type*} (A : I → Module.End ℂ State)
    (h : ∀ i, Commute (A i) catalogueY) :
    ∃ W : Submodule ℂ State, visible ≤ W ∧ W ≠ ⊤ ∧ ∀ i, ∀ v ∈ W, A i v ∈ W :=
  ⟨visible, le_rfl, fun he ↦ vacuum_not_visible (he.symm ▸ Submodule.mem_top),
    fun i ↦ visible_of_commute (h i)⟩

/-- A concrete matrix element from a charged catalogue blade to the neutral line. -/
theorem charged_entry (π : AxisOrder) (T : Turn → Module.End ℂ State)
    (hT : ∀ r, ∀ v ∈ visible, T r v ∈ visible) :
    ∃ r s, (hyperchargeY (label s) : ℂ) ≠ 0 ∧
      (T r + spinGenerator (combinedGenerator (vectorAxes π) (adjointRotation π) r))
        (Pi.single s 1) empty ≠ 0 := by
  by_contra! h
  have he := top_of_source_axes π (W := visible) le_rfl T hT (by
    intro r v hv
    rw [mem_visible]
    have expand : v = ∑ s : Blade, v s • (Pi.single s 1 : State) := by
      ext t
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [expand, map_sum, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro s _
    rw [map_smul, Pi.smul_apply]
    by_cases hs : s = empty
    · rw [hs, (mem_visible v).mp hv, zero_smul]
    · rw [h r s (mt (neutral_iff s).mp hs), smul_zero])
  exact vacuum_not_visible (he.symm ▸ Submodule.mem_top)

/-- The mixing cannot be attributed to an independent hypercharge-preserving action. -/
theorem source_charge_obstruction (π : AxisOrder)
    (T : Turn → Module.End ℂ State) (hT : ∀ r, ∀ v ∈ visible, T r v ∈ visible) :
    ¬ ∀ r, Commute (T r + spinGenerator
      (combinedGenerator (vectorAxes π) (adjointRotation π) r)) catalogueY := by
  intro h
  have he := top_of_source_axes π (W := visible) le_rfl T hT
    (fun r ↦ visible_of_commute (h r))
  exact vacuum_not_visible (he.symm ▸ Submodule.mem_top)

end
end SKEFTHawking.Spin10.Exterior
