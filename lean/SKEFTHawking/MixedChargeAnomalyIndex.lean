import SKEFTHawking.HiddenSectorMixedCharge

/-!
# The `ℤ₁₆` anomaly index of a mixed-charge hidden sector

`HiddenSectorMixedCharge` leaves the `ℤ₁₆` index of a hidden sector as a free function. This module
uses the index of a left-handed Weyl fermion of charge `q` under `Spin ×_{ℤ₂} ℤ₄`,
`(11q³ − 5q)/6 mod 16` (arXiv:2512.25038, Sec. I.2; Hsieh, arXiv:1808.02881). The charge `q` is odd,
because the square of the `ℤ₄` generator is fermion parity.

## Results

* `weylIndex_of_mod_four_eq_one`, `weylIndex_of_mod_four_eq_three`: the index is `1` for
  `q ≡ 1 mod 4` and `−1` for `q ≡ 3 mod 4`.
* `not_cancels_of_even`: a sector with an even number of Weyl fermions never cancels the Standard
  Model index `−3`, for any odd charges.
* `sectorIndex_eq_zero_of_u1_anomaly_free`: a sector whose cubic and linear `U(1)` anomalies vanish
  as integers has index zero. A hidden sector that cancels the Standard Model index must therefore
  carry a perturbative `U(1)` anomaly, which other fields must cancel.
* The eight-fermion assignment `C-1` does not cancel the Standard Model index. The source lists it as
  seven fermions of charge `−1` and one of charge `3` with symmetry `Spin ×_{ℤ₂} ℤ₈`, and gives the
  charges `−2` and `6` after the extension to `Spin × ℤ₁₆`, where the anomaly is trivial.
  `c1_index_source_charges` gives index `8` for the first charges. `c1_charges_even` shows that the
  second charges are not allowed for `Spin ×_{ℤ₂} ℤ₄`. `c1_extended_index` gives index zero for them
  in the extended group.
* `three_unit_charges_cancel`: three fermions of charge `1` cancel the Standard Model index.
-/

namespace SKEFTHawking.MixedChargeAnomalyIndex

/-- The index `(11q³ − 5q)/6 mod 16` of a Weyl fermion of charge `q`. -/
def weylIndex (q : ℤ) : ZMod 16 := ((11 * q ^ 3 - 5 * q) / 6 : ℤ)

/-- The numerator is divisible by six, so the quotient in `weylIndex` is exact. -/
theorem six_dvd (q : ℤ) : 6 ∣ 11 * q ^ 3 - 5 * q := by
  have h : ∀ r : ZMod 6, 11 * r ^ 3 - 5 * r = 0 := by decide
  have := h q
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).1 ?_
  push_cast
  exact this

private theorem weylIndex_eq {q c m : ℤ} (h : 11 * q ^ 3 - 5 * q = 6 * (c + 16 * m)) :
    weylIndex q = c := by
  unfold weylIndex
  rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
  push_cast
  rw [show (16 : ZMod 16) = 0 from rfl]
  ring

theorem weylIndex_of_mod_four_eq_one {q : ℤ} (h : q % 4 = 1) : weylIndex q = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 4 * k + 1 := ⟨q / 4, by omega⟩
  have h6 : (6 : ℤ) ∣ 44 * k ^ 3 + 33 * k ^ 2 + 7 * k := by
    have h : ∀ r : ZMod 6, 44 * r ^ 3 + 33 * r ^ 2 + 7 * r = 0 := by decide
    have := h k
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).1 ?_
    push_cast
    exact this
  obtain ⟨m, hm⟩ := h6
  exact_mod_cast weylIndex_eq (c := 1) (m := m) (by linear_combination 16 * hm)

theorem weylIndex_neg (q : ℤ) : weylIndex (-q) = -weylIndex q := by
  obtain ⟨m, hm⟩ := six_dvd q
  have h' : 11 * (-q) ^ 3 - 5 * (-q) = 6 * (-m) := by linear_combination -hm
  unfold weylIndex
  rw [hm, h', Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
  push_cast
  rfl

theorem weylIndex_of_mod_four_eq_three {q : ℤ} (h : q % 4 = 3) : weylIndex q = -1 := by
  rw [← neg_neg q, weylIndex_neg, weylIndex_of_mod_four_eq_one (by omega)]

/-- The index of a hidden sector is the sum over its fermions. -/
def sectorIndex : Z16Indexing := fun h => ∑ i, weylIndex (h.x_charges i)

/-- The charges are allowed for `Spin ×_{ℤ₂} ℤ₄`. -/
def OddCharges (h : MixedChargeHiddenSector) : Prop := ∀ i, Odd (h.x_charges i)

/-- For odd charges the index has the parity of the number of fermions. -/
theorem sectorIndex_parity {h : MixedChargeHiddenSector} (ho : OddCharges h) :
    ZMod.castHom (show 2 ∣ 16 by norm_num) (ZMod 2) (sectorIndex h) = h.n_weyl := by
  have key : ∀ i, ZMod.castHom (show 2 ∣ 16 by norm_num) (ZMod 2) (weylIndex (h.x_charges i)) = 1 := by
    intro i
    obtain ⟨k, hk⟩ := ho i
    rcases (by omega : h.x_charges i % 4 = 1 ∨ h.x_charges i % 4 = 3) with h1 | h3
    · rw [weylIndex_of_mod_four_eq_one h1, map_one]
    · rw [weylIndex_of_mod_four_eq_three h3]
      decide
  unfold sectorIndex
  rw [map_sum, Finset.sum_congr rfl fun i _ => key i]
  simp

/-- **An even number of Weyl fermions never cancels the Standard Model index.** -/
theorem not_cancels_of_even {h : MixedChargeHiddenSector} (ho : OddCharges h)
    (he : Even h.n_weyl) : ¬ H_MixedChannelZ16Cancels sectorIndex h := by
  intro hc
  have h1 := congrArg (ZMod.castHom (show 2 ∣ 16 by norm_num) (ZMod 2)) hc
  rw [map_add, sectorIndex_parity ho, map_zero, (ZMod.natCast_eq_zero_iff_even).2 he] at h1
  revert h1
  decide

/-- **No index without a perturbative anomaly.** If `∑ q³` and `∑ q` vanish as integers, the index
    vanishes. -/
theorem sectorIndex_eq_zero_of_u1_anomaly_free {h : MixedChargeHiddenSector}
    (h3 : ∑ i, h.x_charges i ^ 3 = 0) (h1 : ∑ i, h.x_charges i = 0) : sectorIndex h = 0 := by
  choose m hm using fun i => six_dvd (h.x_charges i)
  have hw : ∀ i, weylIndex (h.x_charges i) = (m i : ℤ) := fun i => by
    unfold weylIndex
    rw [hm i, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hs : 6 * ∑ i, m i = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_congr rfl fun i _ => hm i, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, h3, h1]
    norm_num
  unfold sectorIndex
  rw [Finset.sum_congr rfl fun i _ => hw i, ← Int.cast_sum, (by omega : ∑ i, m i = 0), Int.cast_zero]

/-- Such a sector does not cancel the Standard Model index. -/
theorem not_cancels_of_u1_anomaly_free {h : MixedChargeHiddenSector}
    (h3 : ∑ i, h.x_charges i ^ 3 = 0) (h1 : ∑ i, h.x_charges i = 0) :
    ¬ H_MixedChannelZ16Cancels sectorIndex h := by
  unfold H_MixedChannelZ16Cancels
  rw [sectorIndex_eq_zero_of_u1_anomaly_free h3 h1]
  decide

/-! ## The assignment `C-1` -/

/-- The eight fermions with the charges that the source gives before the extension. -/
def c1SourceSector : MixedChargeHiddenSector := ⟨8, ![-1, -1, -1, -1, -1, -1, -1, 3]⟩

/-- Read as `ℤ₄` charges, these fermions have index `8`, and the Standard Model needs `3`. -/
theorem c1_index_source_charges : sectorIndex c1SourceSector = 8 := by decide

theorem c1SourceSector_not_cancels : ¬ H_MixedChannelZ16Cancels sectorIndex c1SourceSector :=
  not_cancels_of_even (by unfold OddCharges c1SourceSector; decide) (by decide)

/-- The charges in `c1_wan_wang` are even, so they are not charges of fermions for
    `Spin ×_{ℤ₂} ℤ₄`. -/
theorem c1_charges_even : ∀ i, Even (c1_wan_wang.x_charges i) := by
  unfold c1_wan_wang c1_charges
  decide

/-- The two indices `(q³ mod 16, (q − q³)/2 mod 4)` for `Spin × ℤ₁₆` (arXiv:2512.25038, Sec. I.2). -/
def extendedIndex (q : ℤ) : ZMod 16 × ZMod 4 := ((q ^ 3 : ℤ), ((q - q ^ 3) / 2 : ℤ))

/-- Each fermion of `C-1` has index `(8, 3)`, as in Table 4 of the source. -/
theorem c1_extended_each : ∀ i, extendedIndex (c1_wan_wang.x_charges i) = (8, 3) := by
  unfold c1_wan_wang c1_charges extendedIndex
  decide

/-- The eight fermions together have index zero. The sector is anomaly-free in the extended group,
    so it contributes nothing that could cancel the Standard Model index. -/
theorem c1_extended_index : ∑ i, extendedIndex (c1_wan_wang.x_charges i) = 0 := by
  rw [Finset.sum_congr rfl fun i _ => c1_extended_each i]
  decide

/-! ## A sector that works -/

/-- Three fermions of charge `1`, the charge of three sterile neutrinos, cancel the Standard Model
    index. -/
theorem three_unit_charges_cancel : H_MixedChannelZ16Cancels sectorIndex ⟨3, fun _ => 1⟩ := by
  unfold H_MixedChannelZ16Cancels
  decide

end SKEFTHawking.MixedChargeAnomalyIndex
