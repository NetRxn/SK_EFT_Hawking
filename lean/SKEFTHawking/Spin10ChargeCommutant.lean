import SKEFTHawking.Spin10HyperchargeGenerator

/-!
# Hypercharge commutation on the even exterior representation

For real skew generators, commuting with catalogue hypercharge on the
sixteen states is equivalent to commuting with its real generator on
the ten axes. The vacuum row forces polarization preservation. The
row with both weak modes occupied detects each colour-weak entry.
Conversely, only exchanges of equally weighted modes can survive.

This transfers the obstruction for the doubled vector action to every
permutation of the five mode pairs. The representation and the paired
identification of axes are inputs.
-/

namespace SKEFTHawking.Spin10.Exterior.Charge
open Complex
noncomputable section

def flipAt (i : Mode) (s : Finset Mode) :=
  if i ∈ s then s.erase i else insert i s

def parity (i : Mode) (s : Finset Mode) : ℂ := (-1 : ℂ) ^ (s.filter (· < i)).card

def ph (i : Mode) (s : Finset Mode) : ℂ := if i ∈ s then I else -I

theorem bivector_entry (i j : Mode) (a b : Bool) (v : State) (s : Blade) :
    bivector (i, a) (j, b) v s =
    parity i s.val * (if a then ph i s.val else 1) *
      (parity j (flipAt i s.val) * (if b then ph j (flipAt i s.val) else 1) *
        extendEven v (flipAt j (flipAt i s.val))) := rfl

theorem mem_flip {i j : Mode} (h : i ≠ j) (s : Finset Mode) :
    j ∈ flipAt i s ↔ j ∈ s := by
  unfold flipAt
  split <;> simp [Ne.symm h]

def factor (A : Matrix Axis Axis ℝ) (i j : Mode) (s : Finset Mode) : ℂ :=
  (A (i, false) (j, false) : ℂ) + (A (i, false) (j, true) : ℂ) * ph j s +
  (A (i, true) (j, false) : ℂ) * ph i s + (A (i, true) (j, true) : ℂ) * ph i s * ph j s

theorem cross_entry (A : Matrix Axis Axis ℝ) {i j : Mode} (h : i < j) (s : Blade) (v : State) :
    crossTerm A i j v s = factor A i j s.val * parity i s.val * parity j (flipAt i s.val) *
      extendEven v (flipAt j (flipAt i s.val)) := by
  have he : ph j (flipAt i s.val) = ph j s.val := by simp only [ph, mem_flip h.ne]
  simp [crossTerm, bivector_entry, he, factor]
  ring

def weakPair : Blade := ⟨{3, 4}, by decide⟩

theorem weak_factor (A : Matrix Axis Axis ℝ) {i j : Mode} (hi : i.val < 3) (hj : 3 ≤ j.val)
    (ha : anomalous A i j = 0) (h : factor A i j weakPair.val = 0) :
    ∀ a b, A (i, a) (j, b) = 0 := by
  obtain ⟨h1, h2⟩ := (anomalous_zero_iff _ _ _).mp ha
  have h3 : i ∉ weakPair.val := by fin_cases i <;> first | exact absurd hi (by decide) | decide
  have h4 : j ∈ weakPair.val := by fin_cases j <;> first | exact absurd hj (by decide) | decide
  simp only [factor, ph, if_neg h3, if_pos h4, h1, h2] at h
  rw [Complex.ext_iff] at h
  simp at h
  intro a b
  cases a <;> cases b <;> linarith

def switched (i j : Mode) := flipAt j (flipAt i weakPair.val)

theorem switch_mem (i j k : Mode) (h : i < j) :
    (k ∈ switched i j ↔ k ∈ weakPair.val) ↔ k ≠ i ∧ k ≠ j := by
  have hp (a : Mode) (t : Finset Mode) : a ∈ flipAt a t ↔ a ∉ t := by
    unfold flipAt
    split <;> simp_all
  unfold switched
  by_cases hi : k = i
  · subst k
    rw [mem_flip h.ne', hp]
    tauto
  by_cases hj : k = j
  · subst k
    rw [hp, mem_flip h.ne]
    tauto
  rw [mem_flip (Ne.symm hj), mem_flip (Ne.symm hi)]
  simp [hi, hj]

theorem switch_unique {i j k l : Mode} (h : i < j) (g : k < l)
    (e : switched i j = switched k l) : (i, j) = (k, l) := by
  have both (x : Mode) : (x ≠ i ∧ x ≠ j) ↔ (x ≠ k ∧ x ≠ l) := by
    rw [← switch_mem _ _ _ h,← switch_mem _ _ _ g, e]
  have hi := both i
  have hj := both j
  simp at hi hj
  have hi' : i = k ∨ i = l := or_iff_not_imp_left.mpr hi
  have hj' : j = k ∨ j = l := or_iff_not_imp_left.mpr hj
  rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj' <;>
    first | exact Prod.ext hi' hj' | exact (h.ne (hi'.trans hj'.symm)).elim |
      exact (not_lt_of_ge h.le (by rw [hi', hj']; exact g)).elim

theorem switch_pair (i j : Mode) (hi : i.val < 3) (hj : 3 ≤ j.val) :
    ∃ b : Blade, b.val = switched i j ∧ label b = .Q_L := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hi (by decide) | exact absurd hj (by decide) |
      exact ⟨⟨_, by decide⟩, rfl, by decide⟩

theorem off_target {i j : Mode} (h : i < j) (b : Blade) (hb : b.val = switched i j)
    (k l : Mode) (g : k < l) (hne : (k, l) ≠ (i, j)) :
    extendEven (Pi.single b 1) (switched k l) = 0 := by
  simp only [extendEven, LinearMap.coe_mk, AddHom.coe_mk]
  split
  · apply Pi.single_eq_of_ne
    intro e
    exact hne (switch_unique g h ((congrArg Subtype.val e).trans hb))
  · rfl

/-- On the two-weak-mode row, the chosen source blade singles out one ordered pair. -/
theorem weak_entry (A : Matrix Axis Axis ℝ) {i j : Mode} (h : i < j)
    (b : Blade) (hb : b.val = switched i j) (hl : label b = .Q_L) :
    spinGenerator A (Pi.single b 1) weakPair =
      factor A i j weakPair.val * parity i weakPair.val * parity j (flipAt i weakPair.val) := by
  have hn : weakPair ≠ b := by
    rintro rfl
    revert hl
    decide
  have hz : (Pi.single b 1 : State) weakPair = 0 := Pi.single_eq_of_ne hn _
  simp only [spinGenerator, LinearMap.add_apply, Pi.add_apply, LinearMap.sum_apply,
    Finset.sum_apply,
    LinearMap.smul_apply, Pi.smul_apply, same_mode, hz, mul_zero, smul_zero,
    Finset.sum_const_zero, zero_add]
  let S := (Finset.univ : Finset (Mode × Mode)).filter (fun p ↦ p.1 < p.2)
  change ∑ p ∈ S, crossTerm A p.1 p.2 (Pi.single b 1) weakPair = _
  rw [Finset.sum_eq_single_of_mem (i, j) (by simp [S, h])]
  · rw [cross_entry A h]
    have he : extendEven (Pi.single b 1) (switched i j) = 1 := by
      rw [← hb]
      simp [extendEven, b.property]
    exact (congrArg (fun z ↦ _ * z) he).trans (mul_one _)
  · rintro ⟨k, l⟩ hp hne
    have g : k < l := (Finset.mem_filter.mp hp).2
    rw [cross_entry A g]
    exact mul_eq_zero_of_right _ (off_target h b hb k l g hne)

theorem weak_zero (A : Matrix Axis Axis ℝ) (hc : Commute (spinGenerator A) catalogueY)
    (i j : Mode) (hi : i.val < 3) (hj : 3 ≤ j.val) : factor A i j weakPair.val = 0 := by
  obtain ⟨b, hb, hl⟩ := switch_pair i j hi hj
  have h : i < j := Fin.mk_lt_mk.mpr (lt_of_lt_of_le hi hj)
  have he : catalogueY (Pi.single b 1) =
      (hyperchargeY (label b) : ℂ) • (Pi.single b 1 : State) := by
    funext t
    by_cases e : t = b
    · subst t; rfl
    simp [catalogueY, Pi.single_eq_of_ne e]
  have hv := congrFun (DFunLike.congr_fun hc.eq (Pi.single b 1)) weakPair
  rw [Module.End.mul_apply, Module.End.mul_apply, he, map_smul, Pi.smul_apply, smul_eq_mul] at hv
  have hw (v : State) : catalogueY v weakPair =
      (hyperchargeY (label weakPair) : ℂ) * v weakPair := rfl
  rw [hw, hl, show label weakPair = .e_R_bar by decide, weak_entry A h b hb hl] at hv
  apply (mul_eq_zero.mp (show factor A i j weakPair.val *
    (parity i weakPair.val * parity j (flipAt i weakPair.val)) = 0 by
      norm_num [hyperchargeY] at hv
      linear_combination -6/5 * hv)).resolve_right
  unfold parity
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))

/-- The vacuum and weak-pair rows together recover both real restrictions. -/
theorem necessary {A : Matrix Axis Axis ℝ} (skew : ∀ i j, A i j = -A j i)
    (hc : Commute (spinGenerator A) catalogueY) : Commute A internalY := by
  have hp := (visible_spin_iff_of_invariant skew (T := 0) (by simp)).mp
    (by simpa using visible_of_commute hc)
  refine (Y_separate _).mpr ⟨hp,?_⟩
  have hb (i j : Mode) (hi : i.val < 3) (hj : 3 ≤ j.val) :
      ∀ a b, A (i, a) (j, b) = 0 :=
    weak_factor A hi hj ((commutes_iff_anomalous_zero skew).mp hp i j
      (Fin.mk_lt_mk.mpr (lt_of_lt_of_le hi hj))) (weak_zero A hc i j hi hj)
  rintro ⟨i, a⟩ ⟨j, b⟩
  by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
  · left; exact iff_of_true hi hj
  · right; exact hb _ _ hi (not_lt.mp hj) a b
  · right; rw [skew, hb _ _ hj (not_lt.mp hi), neg_zero]
  · left; exact iff_of_false hi hj

theorem same_occupancy (A : Matrix Axis Axis ℝ) (i j : Mode)
    (h : anomalous A i j = 0) (s : Finset Mode) (hs : i ∈ s ↔ j ∈ s) :
    factor A i j s = 0 := by
  obtain ⟨h1, h2⟩ := (anomalous_zero_iff _ _ _).mp h
  simp only [factor, h1, h2, ph, hs, ofReal_neg]
  split <;> ring_nf <;> simp [I_sq]

def wt (s : Finset Mode) := ∑ i ∈ s, (modeWeight i : ℂ)

theorem toggle_weight (s : Finset Mode) (i : Mode) :
    wt (flipAt i s) = wt s + if i ∈ s then -(modeWeight i : ℂ) else (modeWeight i : ℂ) := by
  unfold wt flipAt
  split
  · rename_i h
    rw [eq_add_neg_iff_add_eq]
    exact Finset.sum_erase_add _ _ h
  · rename_i h
    rw [Finset.sum_insert h, add_comm]

theorem preserves (A : Matrix Axis Axis ℝ) {i j : Mode} (h : i < j)
    (ha : anomalous A i j = 0) (hs : Separate A) (s : Finset Mode) :
    factor A i j s = 0 ∨ wt (flipAt j (flipAt i s)) = wt s := by
  by_cases hr : i.val < 3 ↔ j.val < 3
  · by_cases hm : i ∈ s ↔ j ∈ s
    · exact .inl (same_occupancy A i j ha s hm)
    right
    have hw : modeWeight i = modeWeight j := by simp only [modeWeight, hr]
    rw [toggle_weight, toggle_weight]
    simp only [mem_flip h.ne, hw]
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp_all
  · have hz (a b : Bool) : A (i, a) (j, b) = 0 := (hs _ _).resolve_left hr
    left
    simp [factor, hz]

theorem catalogue_wt (v : State) (s : Blade) : catalogueY v s = wt s.val * v s := by
  change (hyperchargeY (label s) : ℂ) * v s = _
  rw [(label_weights s).1, wt, weighted_sum]
  simp [colors, weaks]

theorem extended_wt (v : State) (s : Finset Mode) :
    extendEven (catalogueY v) s = wt s * extendEven v s := by
  simp only [extendEven, LinearMap.coe_mk, AddHom.coe_mk]
  split
  · exact catalogue_wt v _
  simp

theorem sufficient {A : Matrix Axis Axis ℝ} (skew : ∀ i j, A i j = -A j i)
    (hc : Commute A internalY) : Commute (spinGenerator A) catalogueY := by
  obtain ⟨hp, hs⟩ := (Y_separate _).mp hc
  have hz := (commutes_iff_anomalous_zero skew).mp hp.eq
  show spinGenerator A * catalogueY = catalogueY * spinGenerator A
  apply LinearMap.ext
  intro v
  funext s
  rw [Module.End.mul_apply, Module.End.mul_apply, catalogue_wt]
  let S := (Finset.univ : Finset (Mode × Mode)).filter (fun p ↦ p.1 < p.2)
  have cross : (∑ p ∈ S, crossTerm A p.1 p.2 (catalogueY v) s) =
      wt s.val * ∑ p ∈ S, crossTerm A p.1 p.2 v s := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    rintro ⟨i, j⟩ hij
    have h : i < j := (Finset.mem_filter.mp hij).2
    rw [cross_entry _ h, cross_entry _ h, extended_wt]
    rcases preserves A h (hz _ _ h) hs s.val with e|e
    · simp [e]
    rw [e]
    ring
  simp only [spinGenerator, LinearMap.add_apply, Pi.add_apply, LinearMap.sum_apply,
    Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, same_mode, catalogue_wt]
  rw [mul_add]
  apply congrArg₂ (· + ·) _ cross
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem spin_iff {A : Matrix Axis Axis ℝ} (skew : ∀ i j, A i j = -A j i) :
    Commute (spinGenerator A) catalogueY ↔ Commute A internalY :=
  ⟨necessary skew, sufficient skew⟩

open ADW.Spin4VectorCarrier

/-- Each paired permutation has at least one doubled turn that changes charge. -/
theorem paired_spin (σ : Equiv.Perm Mode) :
    ¬ ∀ r, Commute (spinGenerator (permutedPair σ r)) catalogueY := by
  intro h
  apply paired_order σ
  intro r
  exact necessary (A := permutedPair σ r) (fun _ _ ↦ doubled_skew r 1 _ _) (h r)

end
end SKEFTHawking.Spin10.Exterior.Charge
