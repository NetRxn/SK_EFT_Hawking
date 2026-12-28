import SKEFTHawking.HiddenSectorMixedCharge

/-!
# The `ℤ₁₆` anomaly index of a mixed-charge hidden sector

`HiddenSectorMixedCharge` leaves the `ℤ₁₆` index of a hidden sector as a free function. This module
uses the index of a left-handed Weyl fermion of charge `q` under `Spin ×_{ℤ₂} ℤ₄`,
`(11q³ − 5q)/6 mod 16` (arXiv:2512.25038, Sec. I B; Hsieh, arXiv:1808.02881). The charge `q` is odd,
because the square of the `ℤ₄` generator is fermion parity.

## Results

* `weylIndex_of_mod_four_eq_one`, `weylIndex_of_mod_four_eq_three`: the index is `1` for
  `q ≡ 1 mod 4` and `−1` for `q ≡ 3 mod 4`.
* `not_cancels_of_even`: a sector with an even number of Weyl fermions never cancels the Standard
  Model index `−3`, for any odd charges.
* `sectorIndex_eq_zero_of_u1_anomaly_free`: a sector whose cubic and linear `U(1)` anomalies vanish
  as integers has index zero. If the `ℤ₄` symmetry is part of a `U(1)` with these charges, a hidden
  sector that cancels the Standard Model index has a perturbative `U(1)` anomaly, which the Standard
  Model itself can cancel. If only `ℤ₄` is a symmetry, there is no such condition.
* `mixed_cancels`, `mixed_u1_cancels`: seven fermions with the charges `1, 1, 1, 1, 1, 3, 7` cancel the
  Standard Model index, and with the Standard Model also both `U(1)` anomalies exactly.
* `eq_sterile_of_card_lt_five`: a sector of fewer than five fermions with odd charges that cancels both
  `U(1)` anomalies is the sector of three sterile neutrinos.
* `fiveSector_cancels`: five fermions with the charges `−23, −13, 17, 17, 17` cancel all of them, so five
  is the smallest number for any other sector with odd charges.
* `three_le_finrank_ker`: in a sector with odd charges that cancels the Standard Model index, every
  mass matrix that respects `ℤ₄` has at least three zero modes. `mixedMass_finrank_ker` attains the
  bound, and `even_charge_gets_mass` shows that the charges must be odd.

## Normalization and scope

The charge is `X = 5(B − L) − 4Y` for left-handed fields. For fields without Standard Model charges it
is `5(B − L)`, so the conjugate of a right-handed neutrino has charge `5`. With `B − L` gauged, the
conditions here are the usual ones, `∑ n = 3` and `∑ n³ = 3` for `n = X/5`. Their integer solutions are
well studied (arXiv:1905.13729, arXiv:1912.04804). `CancelsU1` states only these two sums. The mixed
sums with the Standard Model gauge groups do not involve such fields.

A sector with an odd index has no gapped phase that preserves the symmetry. Pairs of fermions whose
charges add to `0 mod 4` can still get a mass. In the seven-fermion sector these are `1 + 3` and `1 + 7`,
and three fermions of charge `1` get no mass term unless `ℤ₄` breaks. Topological order is not a mass
term. With index `2` it can replace two of these three fermions, and one remains. So under `ℤ₄` alone
this sector is three sterile neutrinos and two such pairs. It differs from them only if the `U(1)` with
charge `X` is also a symmetry, and then the pairs are massless too until that `U(1)` breaks. Nothing
here says that such a sector is dark matter.

## Further results

* `singlet_not_cancels`: fermions of charge `0` have index zero. The sterile neutrinos of the
  three-singlet sector have the charge `5` (`three_sterile_cancel`).
* The eight-fermion assignment `C-1` does not cancel the Standard Model index. The source lists it as
  seven fermions of charge `−1` and one of charge `3` with symmetry `Spin ×_{ℤ₂} ℤ₈`, and gives the
  charges `−2` and `6` after the extension to `Spin × ℤ₁₆`, where the anomaly is trivial.
  `c1_index_source_charges` gives index `8` for the first charges. `c1_charges_even` shows that the
  second charges are not allowed for `Spin ×_{ℤ₂} ℤ₄`. `c1_extended_index` gives index zero for them
  in the extended group.
* `three_unit_charges_cancel`: three fermions of charge `1` cancel the Standard Model index.
* `not_cancels_of_even_index`: a sector with an even index does not cancel the Standard Model index. A
  gapped phase that preserves the symmetry and has no particles has an even index (arXiv:2006.16996
  and arXiv:2512.25038, Table 6; obstruction in arXiv:1912.13069), so topological order alone is not
  enough for three generations. `topological_index_two_and_one_sterile` gives the combination that
  arXiv:2006.16996 proposes instead.
-/

namespace SKEFTHawking.MixedChargeAnomalyIndex

open Module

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

/-! ## Mass terms that respect `ℤ₄` -/

/-- If a matrix sends the coordinates in `A` only to the coordinates in `B`, its kernel has dimension
    at least `|A| - |B|`. -/
theorem card_le_card_add_finrank_ker {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (A B : Finset (Fin n))
    (hM : ∀ i j, j ∈ A → M i j ≠ 0 → i ∈ B) :
    A.card ≤ B.card + finrank ℂ (LinearMap.ker M.mulVecLin) := by
  let N : Matrix B A ℂ := M.submatrix (↑) (↑)
  let e : (A → ℂ) →ₗ[ℂ] (Fin n → ℂ) := Function.ExtendByZero.linearMap ℂ ℂ (↑)
  have e1 : ∀ v (j : A), e v j = v j := fun v j =>
    Subtype.val_injective.extend_apply _ _ _
  have he : ∀ (v : A → ℂ) i, M.mulVec (e v) i = ∑ j : A, M i j * v j := fun v i => by
    have h0 : ∀ j ∉ A, e v j = 0 := fun j hj =>
      Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hj (ha ▸ a.2)
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset A.subset_univ fun j _ hj => by
      rw [h0 j hj, mul_zero], ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun j _ => by rw [e1]
  have hk : ∀ v ∈ LinearMap.ker N.mulVecLin, e v ∈ LinearMap.ker M.mulVecLin := fun v hv => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    ext i
    rw [he]
    by_cases hi : i ∈ B
    · exact congrFun hv ⟨i, hi⟩
    · exact Finset.sum_eq_zero fun j _ => by
        rw [not_not.1 fun h => hi (hM i j j.2 h), zero_mul]
  have hinj : Function.Injective e := fun v w h => funext fun j => by
    have := congrFun h j
    rwa [e1, e1] at this
  have h1 := LinearMap.finrank_le_finrank_of_injective
    (f := e.restrict hk) fun v w h => Subtype.ext (hinj (congrArg Subtype.val h))
  have h2 := N.mulVecLin.finrank_range_add_finrank_ker
  have h3 := Submodule.finrank_le (LinearMap.range N.mulVecLin)
  simp only [finrank_fintype_fun_eq_card, Fintype.card_coe] at h2 h3
  omega

/-- **Mass terms leave three fermions massless.** In a sector with odd charges that cancels the
    Standard Model index, every mass matrix that respects `ℤ₄` has at least three zero modes. A mass
    term for two fermions respects `ℤ₄` if their charges add to `0 mod 4`. `M` contains only mass
    terms among the hidden fermions. Interactions, topological order, and masses that mix them with
    Standard Model fermions through the Higgs field are not covered. -/
theorem three_le_finrank_ker {h : MixedChargeHiddenSector} (ho : OddCharges h)
    (hc : H_MixedChannelZ16Cancels sectorIndex h) (M : Matrix (Fin h.n_weyl) (Fin h.n_weyl) ℂ)
    (hM : ∀ i j, M i j ≠ 0 → (h.x_charges i + h.x_charges j) % 4 = 0) :
    3 ≤ finrank ℂ (LinearMap.ker M.mulVecLin) := by
  let A := Finset.univ.filter fun i => h.x_charges i % 4 = 1
  let B := Finset.univ.filter fun i => h.x_charges i % 4 = 3
  have hidx : sectorIndex h = ((A.card - B.card : ℤ) : ZMod 16) := by
    have : ∀ i, weylIndex (h.x_charges i) = (if h.x_charges i % 4 = 1 then 1 else 0)
        - (if h.x_charges i % 4 = 3 then 1 else 0) := fun i => by
      obtain ⟨k, hk⟩ := ho i
      rcases (by omega : h.x_charges i % 4 = 1 ∨ h.x_charges i % 4 = 3) with h1 | h3
      · rw [weylIndex_of_mod_four_eq_one h1, h1]; norm_num
      · rw [weylIndex_of_mod_four_eq_three h3, h3]; norm_num
    unfold sectorIndex
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib, Finset.sum_boole,
      Finset.sum_boole]
    push_cast
    rfl
  have hAB := card_le_card_add_finrank_ker M A B fun i j hj hij => by
    have := hM i j hij
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  have hBA := card_le_card_add_finrank_ker M B A fun i j hj hij => by
    have := hM i j hij
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  unfold H_MixedChannelZ16Cancels at hc
  rw [hidx] at hc
  have h16 : (16 : ℤ) ∣ 13 + (A.card - B.card) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).1 ?_
    push_cast at hc ⊢
    exact hc
  omega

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

/-- With the formula applied to them anyway, the charges `−2` and `6` do not cancel the Standard Model
    index either. -/
theorem c1_not_cancels : ¬ H_MixedChannelZ16Cancels sectorIndex c1_wan_wang := by
  unfold H_MixedChannelZ16Cancels
  decide

/-- The two indices `(q³ mod 16, (q − q³)/2 mod 4)` for `Spin × ℤ₁₆` (arXiv:2512.25038, Sec. I B). -/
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

/-! ## Sectors that work

In each generation the left-handed Standard Model fermions form ten components of charge `1` and five of
charge `−3` (arXiv:2012.15860). -/

/-- The left-handed charges of one generation without a right-handed neutrino. -/
def smGeneration : MixedChargeHiddenSector :=
  ⟨15, ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -3, -3, -3, -3, -3]⟩

/-- One generation has index `15`, so three have `45 = −3`. -/
theorem smGeneration_index : 3 * sectorIndex smGeneration = 13 := by decide

/-- The conjugates of three right-handed neutrinos have charge `5`. -/
theorem three_sterile_cancel : H_MixedChannelZ16Cancels sectorIndex ⟨3, fun _ => 5⟩ := by
  unfold H_MixedChannelZ16Cancels
  decide

/-- Fermions of charge `0` have index zero. The charge is even, so they are not allowed for
    `Spin ×_{ℤ₂} ℤ₄`, and they do not cancel the Standard Model index. -/
theorem singlet_not_cancels (n : ℕ) :
    ¬ H_MixedChannelZ16Cancels sectorIndex (singletMixedSector n) := by
  have h : sectorIndex (singletMixedSector n) = 0 := Finset.sum_eq_zero fun i _ => by
    show weylIndex 0 = 0
    decide
  unfold H_MixedChannelZ16Cancels
  rw [h]
  decide

/-- An even index does not cancel the Standard Model index. -/
theorem not_cancels_of_even_index {a : ZMod 16} (ha : Even a) : 13 + a ≠ 0 := by
  obtain ⟨r, rfl⟩ := ha
  revert r
  decide

/-- Topological order of index `2` together with one sterile neutrino has the required index. -/
theorem topological_index_two_and_one_sterile : 13 + (2 + weylIndex 5) = 0 := by decide

/-- The hidden sector cancels the cubic and the gravitational `U(1)` anomaly of three generations. -/
def CancelsU1 (h : MixedChargeHiddenSector) : Prop :=
  3 * ∑ i, smGeneration.x_charges i ^ 3 + ∑ i, h.x_charges i ^ 3 = 0 ∧
  3 * ∑ i, smGeneration.x_charges i + ∑ i, h.x_charges i = 0

/-- Seven Weyl fermions with small mixed charges. A computer search, which is not part of this file,
    finds no other sector with seven or fewer odd charges of size at most `7`, apart from sectors that
    contain a pair of opposite charges and the three sterile neutrinos. -/
def mixedSector : MixedChargeHiddenSector := ⟨7, ![1, 1, 1, 1, 1, 3, 7]⟩

/-- **A mixed-charge sector that cancels the Standard Model index.** -/
theorem mixed_cancels : OddCharges mixedSector ∧ H_MixedChannelZ16Cancels sectorIndex mixedSector := by
  unfold OddCharges H_MixedChannelZ16Cancels mixedSector
  constructor <;> decide

/-- With three generations it also cancels the cubic and the gravitational `U(1)` anomaly exactly. -/
theorem mixed_u1_cancels : CancelsU1 mixedSector := by
  unfold CancelsU1 mixedSector
  constructor <;> decide

theorem cancelsU1_iff (h : MixedChargeHiddenSector) :
    CancelsU1 h ↔ ∑ i, h.x_charges i ^ 3 = 375 ∧ ∑ i, h.x_charges i = 15 := by
  have h3 : ∑ i, smGeneration.x_charges i ^ 3 = -125 := by decide
  have h1 : ∑ i, smGeneration.x_charges i = -5 := by decide
  unfold CancelsU1
  rw [h3, h1]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- Three odd charges with these sums are all `5`. -/
theorem three_charges_eq_five {a b c : ℤ} (ha : Odd a) (hb : Odd b) (hc : Odd c)
    (h3 : a ^ 3 + b ^ 3 + c ^ 3 = 375) (h1 : a + b + c = 15) : a = 5 ∧ b = 5 ∧ c = 5 := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨l, rfl⟩ := hb
  obtain ⟨m, rfl⟩ := hc
  obtain rfl : m = 6 - k - l := by linarith
  have hp : (7 - k) * ((7 - l) * (k + l + 1)) = 125 := by
    have : 24 * ((7 - k) * ((7 - l) * (k + l + 1))) = 24 * 125 := by linear_combination -h3
    linarith
  have key : ∀ x : ℤ, x ∣ 125 → x = 1 ∨ x = 5 ∨ x = 25 ∨ x = 125 ∨ x = -1 ∨ x = -5 ∨ x = -25 ∨
      x = -125 := by
    intro x hx
    have h' : x.natAbs ∈ Nat.divisors 125 :=
      Nat.mem_divisors.2 ⟨Int.natAbs_dvd_natAbs.2 hx, by norm_num⟩
    rw [show Nat.divisors 125 = {1, 5, 25, 125} by decide] at h'
    simp only [Finset.mem_insert, Finset.mem_singleton] at h'
    omega
  have hk := key (7 - k) (Dvd.intro _ hp)
  have hl := key (7 - l) (Dvd.intro ((7 - k) * (k + l + 1)) (by linear_combination hp))
  have ek : k = 7 - (7 - k) := by ring
  have el : l = 7 - (7 - l) := by ring
  rcases hk with h | h | h | h | h | h | h | h <;> rw [h] at ek <;> subst ek <;>
    rcases hl with h' | h' | h' | h' | h' | h' | h' | h' <;> rw [h'] at el <;> subst el <;>
    first | (exfalso; norm_num at hp; done) | norm_num

/-- A sector with odd charges that cancels both `U(1)` anomalies has an odd number of fermions. -/
theorem odd_card_of_cancelsU1 {h : MixedChargeHiddenSector} (ho : OddCharges h)
    (hc : CancelsU1 h) : Odd h.n_weyl := by
  have h1 := ((cancelsU1_iff h).1 hc).2
  have h2 : ((∑ i, h.x_charges i : ℤ) : ZMod 2) = h.n_weyl := by
    push_cast
    rw [Finset.sum_congr rfl fun i _ => (ZMod.intCast_eq_one_iff_odd.2 (ho i))]
    simp
  rw [h1] at h2
  rw [← ZMod.natCast_eq_one_iff_odd, ← h2]
  decide

/-- **Fewer than five fermions.** The only such sector has three fermions of charge `5`, which are the
    sterile neutrinos. -/
theorem eq_sterile_of_card_lt_five {h : MixedChargeHiddenSector} (ho : OddCharges h)
    (hc : CancelsU1 h) (hn : h.n_weyl < 5) : h = ⟨3, fun _ => 5⟩ := by
  have hodd := odd_card_of_cancelsU1 ho hc
  obtain ⟨h3, h1⟩ := (cancelsU1_iff h).1 hc
  obtain ⟨n, x⟩ := h
  dsimp only at *
  interval_cases n
  · simp at hodd
  · simp only [Fin.sum_univ_one] at h3 h1
    rw [h1] at h3
    norm_num at h3
  · exact absurd hodd (by decide)
  · simp only [Fin.sum_univ_three] at h3 h1
    obtain ⟨a, b, c⟩ := three_charges_eq_five (ho 0) (ho 1) (ho 2) h3 h1
    congr
    funext i
    fin_cases i <;> assumption
  · exact absurd hodd (by decide)

/-- Five fermions, none with the charge of a sterile neutrino. -/
def fiveSector : MixedChargeHiddenSector := ⟨5, ![-23, -13, 17, 17, 17]⟩

/-- **Five fermions are enough.** -/
theorem fiveSector_cancels : OddCharges fiveSector ∧ CancelsU1 fiveSector ∧
    H_MixedChannelZ16Cancels sectorIndex fiveSector ∧ ∀ i, fiveSector.x_charges i ≠ 5 := by
  unfold OddCharges CancelsU1 H_MixedChannelZ16Cancels fiveSector
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> decide

/-- Three fermions of charge `1` cancel the Standard Model index. They do not cancel the `U(1)`
    anomalies. -/
theorem three_unit_charges_cancel : H_MixedChannelZ16Cancels sectorIndex ⟨3, fun _ => 1⟩ := by
  unfold H_MixedChannelZ16Cancels
  decide

/-- A mass matrix for the seven-fermion sector that pairs `1` with `3` and `1` with `7`. -/
def mixedMass : Matrix (Fin 7) (Fin 7) ℂ := fun i j =>
  if (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0) ∨ (i = 1 ∧ j = 6) ∨ (i = 6 ∧ j = 1) then 1 else 0

theorem mixedMass_respects (i j : Fin 7) (h : mixedMass i j ≠ 0) :
    (mixedSector.x_charges i + mixedSector.x_charges j) % 4 = 0 := by
  have hh : (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0) ∨ (i = 1 ∧ j = 6) ∨ (i = 6 ∧ j = 1) := by
    by_contra hc
    exact h (ite_eq_right hc)
  rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- **The bound of `three_le_finrank_ker` is attained.** -/
theorem mixedMass_finrank_ker : finrank ℂ (LinearMap.ker mixedMass.mulVecLin) = 3 := by
  apply le_antisymm
  · let p : (Fin 7 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := LinearMap.funLeft ℂ ℂ ![2, 3, 4]
    have hinj : Function.Injective (p.comp (LinearMap.ker mixedMass.mulVecLin).subtype) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨v, hv⟩ h
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have q0 := congrFun hv 0
      have q1 := congrFun hv 1
      have q5 := congrFun hv 5
      have q6 := congrFun hv 6
      have r0 := congrFun h 0
      have r1 := congrFun h 1
      have r2 := congrFun h 2
      simp [mixedMass, Matrix.mulVec, dotProduct] at q0 q1 q5 q6
      simp [p, LinearMap.funLeft_apply] at r0 r1 r2
      apply Subtype.ext
      funext i
      fin_cases i <;> simp_all
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  · exact three_le_finrank_ker mixed_cancels.1 mixed_cancels.2 mixedMass mixedMass_respects

/-- **Odd charges are needed in `three_le_finrank_ker`.** The formula gives one fermion of charge `−2`
    the index `3`, and `ℤ₄` allows its mass term. -/
theorem even_charge_gets_mass : H_MixedChannelZ16Cancels sectorIndex ⟨1, fun _ => -2⟩ ∧
    ((-2 : ℤ) + -2) % 4 = 0 ∧
    finrank ℂ (LinearMap.ker (1 : Matrix (Fin 1) (Fin 1) ℂ).mulVecLin) = 0 := by
  refine ⟨?_, by decide, by simp⟩
  unfold H_MixedChannelZ16Cancels
  decide

end SKEFTHawking.MixedChargeAnomalyIndex
