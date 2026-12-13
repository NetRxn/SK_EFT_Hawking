import SKEFTHawking.Spin10Sixteen

/-!
# Vacuum closure in the five-mode even exterior coefficient space

A state assigns complex coefficients to increasing even wedges. We use the signed
coordinate formula for two successive interior products. Their availability as
symmetries of a physical subspace is extra input. The calculation neither constructs
a Spin(10) action nor identifies the vacuum with a particular particle.
-/

namespace SKEFTHawking.Spin10.Exterior

noncomputable section

abbrev Mode := Fin 5
abbrev Blade := {s : Finset Mode // s.card % 2 = 0}
abbrev State := Blade → ℂ

/-- The three ranks of the coefficient basis match the existing branching count. -/
theorem state_finrank : Module.finrank ℂ State = 2 ^ (5 - 1) := by
  let level (n : ℕ) := (Finset.univ : Finset Mode).powersetCard n
  have disj (m n : ℕ) (h : m ≠ n) : Disjoint (level m) (level n) := by
    simp only [Finset.disjoint_left, level, Finset.mem_powersetCard_univ]
    exact fun _ hm hn ↦ h (hm.symm.trans hn)
  rw [Module.finrank_pi, ← weyl_spinor_as_even_exterior]
  have hc : Fintype.card Blade = ((level 0 ∪ level 2) ∪ level 4).card := by
    apply Fintype.card_of_subtype
    intro s
    have hs := Finset.card_le_univ s
    simp only [Mode, Fintype.card_fin] at hs
    simp only [level, Finset.mem_union, Finset.mem_powersetCard_univ]
    omega
  rw [hc, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨disj 0 4 (by decide), disj 2 4 (by decide)⟩),
    Finset.card_union_of_disjoint (disj 0 2 (by decide))]
  simp [level, Mode, su5dim]

def empty : Blade := ⟨∅, by simp⟩

/-- The unit coefficient of the empty wedge. -/
def vacuum : State := Pi.single empty 1

/-- Positive even degrees only. -/
def visible : Submodule ℂ State := LinearMap.ker (LinearMap.proj empty)

theorem mem_visible (v : State) : v ∈ visible ↔ v empty = 0 := Iff.rfl

theorem vacuum_not_visible : vacuum ∉ visible := by simp [mem_visible, vacuum]

theorem visible_finrank : Module.finrank ℂ visible = 15 := by
  let f : State →ₗ[ℂ] ℂ := LinearMap.proj empty
  have hs : Function.Surjective f := fun c ↦ ⟨Pi.single empty c, by simp [f]⟩
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, state_finrank] at hr
  change Module.finrank ℂ (LinearMap.ker f) = 15
  omega

/-- Each output coefficient depends only on input coefficients of its own degree. -/
def PreservesDegree (T : Module.End ℂ State) : Prop :=
  ∀ (v : State) (s : Blade), (∀ t : Blade, t.val.card = s.val.card → v t = 0) → T v s = 0

/-- Degree preservation alone allows the entire 15-dimensional space without the vacuum. -/
theorem visible_invariant {T : Module.End ℂ State} (h : PreservesDegree T)
    {v : State} (hv : v ∈ visible) : T v ∈ visible := by
  apply h v empty
  intro t ht
  have he : t = empty := Subtype.ext (Finset.card_eq_zero.mp ht)
  exact he.symm ▸ (mem_visible v).mp hv

/-- An operator with even one nonzero matrix element from the 15 to the empty wedge
forces any invariant extension of the 15 to contain every state. -/
theorem top_of_mixing {W : Submodule ℂ State} (hw : visible ≤ W)
    {T : Module.End ℂ State} (stable : ∀ v ∈ W, T v ∈ W)
    {u : State} (hu : u ∈ visible) (mix : T u empty ≠ 0) : W = ⊤ := by
  apply eq_top_iff.mpr
  intro v _
  have hm := W.smul_mem (v empty / T u empty) (stable u (hw hu))
  exact (W.sub_mem_iff_left hm).mp (hw (by simp [mem_visible, div_mul_cancel₀ _ mix]))

/-- Place two new, distinct modes in a residual wedge. -/
def prepend (i j : Mode) (s : Blade) (h : i ≠ j ∧ i ∉ s.val ∧ j ∉ s.val) : Blade :=
  ⟨insert i (insert j s.val), by
    rw [Finset.card_insert_of_notMem (by simp [h.1, h.2.1]),
      Finset.card_insert_of_notMem h.2.2]
    have := s.property
    omega⟩

/-- The number of swaps to remove i first, then j, from the sorted input wedge. -/
def swaps (i j : Mode) (s : Blade) : ℕ :=
  ((insert j s.val).filter (· < i)).card + (s.val.filter (· < j)).card

/-- Signed pair contraction, by reading the unique possible source at every output. -/
def contract (i j : Mode) : Module.End ℂ State where
  toFun v s := if h : i ≠ j ∧ i ∉ s.val ∧ j ∉ s.val then
    (-1 : ℂ) ^ swaps i j s * v (prepend i j s h) else 0
  map_add' v w := by ext s; simp [mul_add]; split <;> simp
  map_smul' a v := by ext s; simp [mul_left_comm]

/-- Swapping the order of two distinct deletions reverses the sign on every state. -/
theorem contract_reverse {i j : Mode} (hij : i < j) : contract j i = -contract i j := by
  ext v s
  by_cases h : i ≠ j ∧ i ∉ s.val ∧ j ∉ s.val
  · have h' : j ≠ i ∧ j ∉ s.val ∧ i ∉ s.val := ⟨h.1.symm, h.2.2, h.2.1⟩
    have he : prepend j i s h' = prepend i j s h := Subtype.ext (Finset.insert_comm ..)
    have hc : swaps j i s = swaps i j s + 1 := by
      simp only [swaps, Finset.filter_insert, if_pos hij, if_neg (not_lt_of_ge hij.le)]
      rw [Finset.card_insert_of_notMem (by simp [h.2.1])]
      omega
    simp [contract, h, h', he, hc, pow_succ]
  · have h' : ¬(j ≠ i ∧ j ∉ s.val ∧ i ∉ s.val) := fun h' ↦
      h ⟨h'.1.symm, h'.2.2, h'.2.1⟩
    simp [contract, h, h']

theorem card_prepend (i j : Mode) (s : Blade) (h : i ≠ j ∧ i ∉ s.val ∧ j ∉ s.val) :
    (prepend i j s h).val.card = s.val.card + 2 := by
  unfold prepend
  simp [Finset.card_insert_of_notMem, h.1, h.2.1, h.2.2]

/-- Contraction can only read a coefficient two degrees higher. -/
theorem contract_source {i j : Mode} {v : State} {s : Blade} (hv : contract i j v s ≠ 0) :
    ∃ t : Blade, v t ≠ 0 ∧ t.val.card = s.val.card + 2 := by
  simp only [contract, LinearMap.coe_mk, AddHom.coe_mk] at hv
  split at hv
  next h =>
    exact ⟨_, right_ne_zero_of_mul hv, card_prepend i j s h⟩
  next => contradiction

/-- A nonempty occupied wedge admits a pair deletion with nonzero residual coefficient.
For fixed output and deletions there is only one source, so no cancellation is possible. -/
theorem exists_contract {v : State} {t : Blade} (hv : v t ≠ 0) (ht : t ≠ empty) :
    ∃ i j : Mode, i ≠ j ∧ contract i j v ≠ 0 := by
  have hpos : t.val.card ≠ 0 := fun h ↦ ht (Subtype.ext (Finset.card_eq_zero.mp h))
  have he := t.property
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < t.val.card by omega)
  have hj' : j ∈ t.val.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  let s : Blade := ⟨(t.val.erase i).erase j, by
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi]
    omega⟩
  have h : i ≠ j ∧ i ∉ s.val ∧ j ∉ s.val := by simp [s, hij]
  have heq : prepend i j s h = t := by
    apply Subtype.ext
    simp only [prepend, s, Finset.insert_erase hj', Finset.insert_erase hi]
  refine ⟨i, j, hij, fun hz ↦ ?_⟩
  have hc := congrFun hz s
  simp [contract, h, heq, hv] at hc

private theorem vacuum_of_support {W : Submodule ℂ State} {v : State}
    (hw : v ∈ W) (hv : v ≠ 0) (hs : ∀ s, v s ≠ 0 → s = empty) : vacuum ∈ W := by
  have heq : v = v empty • vacuum := by
    ext s
    by_cases he : s = empty
    · simp [he, vacuum]
    · have hz := not_not.mp (mt (hs s) he)
      simp [vacuum, he, hz]
  have hne : v empty ≠ 0 := fun hz ↦ hv (heq.trans (by rw [hz, zero_smul]))
  exact (W.smul_mem_iff hne).mp (heq ▸ hw)

/-- A single contraction suffices for a subspace containing its two-mode basis vector. -/
theorem vacuum_of_pair {W : Submodule ℂ State} {i j : Mode} (hij : i ≠ j)
    (stable : ∀ v ∈ W, contract i j v ∈ W)
    (pair : Pi.single (prepend i j empty (by simp [hij, empty])) (1 : ℂ) ∈ W) :
    vacuum ∈ W := by
  have h : i ≠ j ∧ i ∉ empty.val ∧ j ∉ empty.val := by simp [hij, empty]
  apply vacuum_of_support (stable _ pair)
  · intro hz
    have hc := congrFun hz empty
    simp [contract, h] at hc
  · intro s hs
    obtain ⟨t, ht, he⟩ := contract_source hs
    simp only [Pi.single_apply] at ht
    split at ht
    next ht' =>
      rw [ht', card_prepend] at he
      exact Subtype.ext (Finset.card_eq_zero.mp (Nat.add_right_cancel he.symm))
    next => contradiction

/-- Even without assuming an entire multiplet, closure under all pair contractions
forces the vacuum into every nonzero subspace. Each step lowers the degree bound. -/
theorem vacuum_of_nonzero {W : Submodule ℂ State}
    (stable : ∀ i j, i ≠ j → ∀ v ∈ W, contract i j v ∈ W)
    (hne : W ≠ ⊥) : vacuum ∈ W := by
  obtain ⟨v, hw, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have bound : ∀ s : Blade, v s ≠ 0 → s.val.card ≤ 5 := by
    intro s _
    simpa [Mode] using Finset.card_le_univ s.val
  generalize 5 = n at bound
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hs : ∀ s, v s ≠ 0 → s = empty
    · exact vacuum_of_support hw hv hs
    push Not at hs
    obtain ⟨t, ht, ht'⟩ := hs
    obtain ⟨i, j, hij, hc⟩ := exists_contract ht ht'
    have hpos : t.val.card ≠ 0 := fun h ↦ ht' (Subtype.ext (Finset.card_eq_zero.mp h))
    have := bound t ht
    apply ih (n - 1) (by omega) _ (stable i j hij _ hw) hc
    intro s hs
    obtain ⟨u, hu, he⟩ := contract_source hs
    have := bound u hu
    omega

/-- In particular, one allowed pair contraction already completes the 15. -/
theorem top_of_contract {W : Submodule ℂ State} (hw : visible ≤ W)
    {i j : Mode} (hij : i ≠ j) (stable : ∀ v ∈ W, contract i j v ∈ W) : W = ⊤ := by
  have h : i ≠ j ∧ i ∉ empty.val ∧ j ∉ empty.val := by simp [hij, empty]
  have he : empty ≠ prepend i j empty h := by
    intro he
    have hc := card_prepend i j empty h
    rw [← he] at hc
    omega
  apply top_of_mixing hw stable (u := Pi.single (prepend i j empty h) 1)
  · simp [mem_visible, he]
  · simp [contract, h]

end

end SKEFTHawking.Spin10.Exterior
