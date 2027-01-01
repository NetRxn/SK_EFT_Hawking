import SKEFTHawking.TopologicalBand.GapClosingCharge
import SKEFTHawking.TopologicalBand.WilsonDiracPositive

/-!
# The phase diagram of the two-dimensional Wilson-Dirac model

The field is `d = (sin p₁, sin p₂, m + cos p₁ + cos p₂)` with the real mass `m`. The Chern number is
that of the occupied band, as in `wilsonDiracAnalyticChern`.

* `continuumPauliChern_eq_zero_of_avoids`: a field whose direction `d / |d|` misses one unit vector
  has Chern number zero. `continuumPauliChern_eq_zero_of_third_pos` is the case in which the third
  component is positive wherever the other two vanish.
* `continuumPauliChern_translate`: a shift of the momenta does not change the Chern number.
* `wilsonDiracD_gapped_iff`: the field has a zero exactly for `m = -2, 0, 2`.
* `wilsonDiracChern_neg`: the Chern number is odd in the mass.
* `wilsonDiracChern_of_two_lt_abs`, `wilsonDiracChern_of_pos_of_lt_two`,
  `wilsonDiracChern_of_neg_two_lt_of_neg`, `wilsonDiracChern_phase_diagram`: the Chern number is `0`
  for `|m| > 2`, `1` for `0 < m < 2` and `-1` for `-2 < m < 0`.
* `wilsonMassFamily_gapClosingCharge_neg_two`, `wilsonMassFamily_gapClosingCharge_zero`,
  `wilsonMassFamily_gapClosingCharge_two`: the charges of the three gap closings are `-1, 2, -1`.
* `exists_two_zeros_of_gapClosingCharge_ne_zero`: on a closed circle of slices a charged gap closing
  is accompanied by a second one, because the charges of two complementary arcs add up to zero
  (`gapClosingCharge_add_complement`). `wilsonWeyl_gapClosingCharge` is an example with the charges
  `1` and `-1`.

## Scope

Two bands. The value at `m = 1` is the integral in `WilsonDiracPositive`, and everything else
follows from homotopies and the reversal `d ↦ -d`. The sign of the Chern number depends on the
orientation of the momenta and on the choice of the occupied band, and other texts have the opposite
sign. The results are standard: X.-L. Qi, Y.-S. Wu and S.-C. Zhang, Phys. Rev. B 74, 085308 (2006)
for the model, H. B. Nielsen and M. Ninomiya, Nucl. Phys. B 185, 20 (1981) for the pairs of nodes.
No novelty is claimed.
-/

namespace SKEFTHawking.TopologicalBand

open Matrix Set SKEFTHawking.Topological

noncomputable section

/-! ## A field that misses one direction -/

/-- A constant field has Chern number zero. -/
theorem continuumPauliChern_const (v : Fin 3 → ℝ) : continuumPauliChern (fun _ ↦ v) = 0 := by
  simp [continuumPauliChern, sphereAreaDensity, dotProduct]

private theorem sphereNormalize_smul {c : ℝ} (hc : 0 < c) {n : Fin 3 → ℝ} (hn : dNormSq n = 1) :
    sphereNormalize (c • n) = n := by
  have h : dNormSq (c • n) = c ^ 2 := by
    have h1 : dNormSq (c • n) = c ^ 2 * dNormSq n := by
      simp only [dNormSq, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, hn, mul_one]
  rw [sphereNormalize, h, Real.sqrt_sq hc.le, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- **A band whose direction misses one point of the sphere is trivial.** If `d / |d|` never equals
the unit vector `n`, the Chern number is zero: the path `(1 - s) d - s n` has no zero and ends at a
constant field. -/
theorem continuumPauliChern_eq_zero_of_avoids {d : ℝ × ℝ → Fin 3 → ℝ} (hd : ContDiff ℝ 2 d)
    (hdx : ∀ r, d (2 * Real.pi, r) = d (0, r)) (hdy : ∀ r, d (r, 2 * Real.pi) = d (r, 0))
    (hg : ∀ p, d p ≠ 0) {n : Fin 3 → ℝ} (hn : dNormSq n = 1)
    (hav : ∀ p, sphereNormalize (d p) ≠ n) : continuumPauliChern d = 0 := by
  have h := continuumPauliChern_homotopy (fun q ↦ (1 - q.1) • d q.2 - q.1 • n)
    (((contDiff_const.sub contDiff_fst).smul (hd.comp contDiff_snd)).sub
      (contDiff_fst.smul contDiff_const))
    (fun s hs p h0 ↦ ?_) (fun s r ↦ by simp only [hdx]) (fun s r ↦ by simp only [hdy])
  · simpa [continuumPauliChern_const] using h
  · have h1 : (1 - s) • d p = s • n := sub_eq_zero.mp h0
    rcases hs.2.eq_or_lt with h2 | h2
    · rw [h2, sub_self, zero_smul, one_smul] at h1
      rw [← h1] at hn
      simp [dNormSq] at hn
    · have h3 : 0 < 1 - s := sub_pos.mpr h2
      have h4 : d p = (s / (1 - s)) • n := by
        rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ h3.ne', one_smul]
      rcases hs.1.eq_or_lt with h5 | h5
      · exact hg p (by rw [h4, ← h5, zero_div, zero_smul])
      · exact hav p (by rw [h4, sphereNormalize_smul (div_pos h5 h3) hn])

/-- **The test at the poles.** If the third component is positive wherever the other two vanish, the
Chern number is zero. -/
theorem continuumPauliChern_eq_zero_of_third_pos {d : ℝ × ℝ → Fin 3 → ℝ} (hd : ContDiff ℝ 2 d)
    (hdx : ∀ r, d (2 * Real.pi, r) = d (0, r)) (hdy : ∀ r, d (r, 2 * Real.pi) = d (r, 0))
    (h : ∀ p, d p 0 = 0 → d p 1 = 0 → 0 < d p 2) : continuumPauliChern d = 0 := by
  have hg (p) : d p ≠ 0 := fun h0 ↦
    (h p (congrFun h0 0) (congrFun h0 1)).ne' (congrFun h0 2)
  refine continuumPauliChern_eq_zero_of_avoids hd hdx hdy hg (n := ![0, 0, -1])
    (by simp [dNormSq]) fun p hp ↦ ?_
  have hr : 0 < (√(dNormSq (d p)))⁻¹ := inv_pos.mpr (blochPauli_gap_pos _ (hg p))
  have h0 : (√(dNormSq (d p)))⁻¹ * d p 0 = 0 := congrFun hp 0
  have h1 : (√(dNormSq (d p)))⁻¹ * d p 1 = 0 := congrFun hp 1
  have h2 : (√(dNormSq (d p)))⁻¹ * d p 2 = -1 := congrFun hp 2
  have h3 := mul_pos hr (h p ((mul_eq_zero.mp h0).resolve_left hr.ne')
    ((mul_eq_zero.mp h1).resolve_left hr.ne'))
  linarith

/-! ## Shifted momenta -/

/-- **A shift of the momenta does not change the Chern number** of a gapped periodic field. -/
theorem continuumPauliChern_translate {d : ℝ × ℝ → Fin 3 → ℝ} (hd : ContDiff ℝ 2 d)
    (hdx : ∀ r s, d (r + 2 * Real.pi, s) = d (r, s))
    (hdy : ∀ r s, d (r, s + 2 * Real.pi) = d (r, s)) (hg : ∀ p, d p ≠ 0) (v : ℝ × ℝ) :
    continuumPauliChern (fun p ↦ d (p + v)) = continuumPauliChern d := by
  have hc : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ ↦ q.2 + q.1 • v := by fun_prop
  have h := continuumPauliChern_homotopy (fun q ↦ d (q.2 + q.1 • v)) (hd.comp hc)
    (fun s _ p ↦ hg _) (fun s r ↦ ?_) (fun s r ↦ ?_)
  · simpa using h.symm
  · change d (2 * Real.pi + s * v.1, r + s * v.2) = d (0 + s * v.1, r + s * v.2)
    rw [add_comm (2 * Real.pi), hdx, zero_add]
  · change d (r + s * v.1, 2 * Real.pi + s * v.2) = d (r + s * v.1, 0 + s * v.2)
    rw [add_comm (2 * Real.pi), hdy, zero_add]

/-! ## The Wilson-Dirac field with the mass as parameter -/

/-- The Wilson-Dirac field as a family in the mass `z`. -/
def wilsonMassFamily (q : ℝ × ℝ × ℝ) : Fin 3 → ℝ := wilsonDiracD q.1 q.2

/-- The family is smooth in the mass and the momenta. -/
theorem contDiff_wilsonMassFamily : ContDiff ℝ 2 wilsonMassFamily := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ ↦ Real.sin q.2.1
    fun_prop
  · change ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ ↦ Real.sin q.2.2
    fun_prop
  · change ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ ↦ q.1 + Real.cos q.2.1 + Real.cos q.2.2
    fun_prop

/-- The family agrees on the edges `p₁ = 0` and `p₁ = 2π`. -/
theorem wilsonMassFamily_first_edge (z r : ℝ) :
    wilsonMassFamily (z, 2 * Real.pi, r) = wilsonMassFamily (z, 0, r) := by
  simp [wilsonMassFamily, wilsonDiracD]

/-- The family agrees on the edges `p₂ = 0` and `p₂ = 2π`. -/
theorem wilsonMassFamily_second_edge (z r : ℝ) :
    wilsonMassFamily (z, r, 2 * Real.pi) = wilsonMassFamily (z, r, 0) := by
  simp [wilsonMassFamily, wilsonDiracD]

/-- **The gap closes exactly at `m = -2, 0, 2`.** The zeros are at the momentum `(0, 0)` for
`m = -2`, at `(0, π)` and `(π, 0)` for `m = 0` and at `(π, π)` for `m = 2`, up to periods (a
remark). -/
theorem wilsonDiracD_gapped_iff (m : ℝ) :
    (∀ p, wilsonDiracD m p ≠ 0) ↔ m ≠ -2 ∧ m ≠ 0 ∧ m ≠ 2 := by
  constructor
  · intro hg
    refine ⟨fun h ↦ hg (0, 0) ?_, fun h ↦ hg (0, Real.pi) ?_, fun h ↦ hg (Real.pi, Real.pi) ?_⟩ <;>
    · ext i
      fin_cases i <;> norm_num [wilsonDiracD, h]
  · rintro ⟨h1, h2, h3⟩ p h0
    have hx : Real.sin p.1 = 0 := congrFun h0 0
    have hy : Real.sin p.2 = 0 := congrFun h0 1
    have hz : m + Real.cos p.1 + Real.cos p.2 = 0 := congrFun h0 2
    rcases Real.sin_eq_zero_iff_cos_eq.mp hx with h | h <;>
      rcases Real.sin_eq_zero_iff_cos_eq.mp hy with h' | h' <;> rw [h, h'] at hz
    · exact h1 (by linarith)
    · exact h2 (by linarith)
    · exact h2 (by linarith)
    · exact h3 (by linarith)

/-- For a gapped mass the coordinate integral is the invariant `wilsonDiracAnalyticChern`. -/
theorem wilsonDiracAnalyticChern_eq {m : ℝ} (hg : ∀ p, wilsonDiracD m p ≠ 0) :
    wilsonDiracAnalyticChern m = continuumPauliChern (wilsonDiracD m) :=
  occupiedPauli_integral_coordinate_identity (contDiff_wilsonDiracD m) fun p _ ↦ hg p

/-- **The Chern number is odd in the mass**, because `d₋ₘ (p + (π, π)) = -dₘ p`. -/
theorem wilsonDiracChern_neg {m : ℝ} (hg : ∀ p, wilsonDiracD m p ≠ 0) :
    continuumPauliChern (wilsonDiracD (-m)) = -continuumPauliChern (wilsonDiracD m) := by
  have hg' : ∀ p, wilsonDiracD (-m) p ≠ 0 := by
    obtain ⟨h1, h2, h3⟩ := (wilsonDiracD_gapped_iff m).mp hg
    exact (wilsonDiracD_gapped_iff _).mpr
      ⟨fun h ↦ h3 (by linarith), neg_ne_zero.mpr h2, fun h ↦ h1 (by linarith)⟩
  have he : (fun p ↦ -wilsonDiracD m p) =
      fun p ↦ wilsonDiracD (-m) (p + (Real.pi, Real.pi)) := by
    funext p i
    fin_cases i <;> simp [wilsonDiracD]
    ring
  rw [← continuumPauliChern_neg, he, continuumPauliChern_translate (contDiff_wilsonDiracD _)
    (fun r s ↦ by simp [wilsonDiracD]) (fun r s ↦ by simp [wilsonDiracD]) hg']

private theorem chern_of_two_lt {m : ℝ} (hm : 2 < m) :
    continuumPauliChern (wilsonDiracD m) = 0 :=
  continuumPauliChern_eq_zero_of_third_pos (contDiff_wilsonDiracD m)
    (wilsonMassFamily_first_edge m) (wilsonMassFamily_second_edge m) fun p _ _ ↦ by
      change 0 < m + Real.cos p.1 + Real.cos p.2
      linarith [Real.neg_one_le_cos p.1, Real.neg_one_le_cos p.2]

/-- **The trivial phases.** For `|m| > 2` the Chern number is zero. -/
theorem wilsonDiracChern_of_two_lt_abs {m : ℝ} (hm : 2 < |m|) :
    continuumPauliChern (wilsonDiracD m) = 0 := by
  rcases lt_abs.mp hm with h | h
  · exact chern_of_two_lt h
  · have hg : ∀ p, wilsonDiracD (-m) p ≠ 0 := (wilsonDiracD_gapped_iff _).mpr
      ⟨by linarith, by linarith, h.ne'⟩
    have h1 := wilsonDiracChern_neg hg
    rwa [neg_neg, chern_of_two_lt h, neg_zero] at h1

/-- **The phase with Chern number one**, for `0 < m < 2`. The value at `m = 1` is
`wilsonDiracAnalyticChern_one`, and the gap stays open between `m` and `1`. -/
theorem wilsonDiracChern_of_pos_of_lt_two {m : ℝ} (h0 : 0 < m) (h2 : m < 2) :
    continuumPauliChern (wilsonDiracD m) = 1 := by
  have hg (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 2) : ∀ p, wilsonDiracD z p ≠ 0 :=
    (wilsonDiracD_gapped_iff z).mpr ⟨by linarith [hz.1], hz.1.ne', hz.2.ne⟩
  have h1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
  have h : sliceChern wilsonMassFamily m = sliceChern wilsonMassFamily 1 :=
    sliceChern_eq_of_gapped contDiff_wilsonMassFamily wilsonMassFamily_first_edge
      wilsonMassFamily_second_edge fun z hz ↦ hg z (ordConnected_Ioo.uIcc_subset ⟨h0, h2⟩ h1 hz)
  exact h.trans ((wilsonDiracAnalyticChern_eq (hg 1 h1)).symm.trans wilsonDiracAnalyticChern_one)

/-- **The phase with Chern number minus one**, for `-2 < m < 0`. -/
theorem wilsonDiracChern_of_neg_two_lt_of_neg {m : ℝ} (h2 : -2 < m) (h0 : m < 0) :
    continuumPauliChern (wilsonDiracD m) = -1 := by
  have hg : ∀ p, wilsonDiracD (-m) p ≠ 0 := (wilsonDiracD_gapped_iff _).mpr
    ⟨by linarith, by linarith, by linarith⟩
  have h1 := wilsonDiracChern_neg hg
  rwa [neg_neg, wilsonDiracChern_of_pos_of_lt_two (m := -m) (by linarith) (by linarith)] at h1

/-- **The phase diagram in one formula**, for every mass with a gap. Each of the four momenta `0`
or `π` in each direction contributes half the sign of its mass: `m + 2` at `(0, 0)` and `m - 2` at
`(π, π)` with the sign `-1`, and `m` twice with the sign `1`. -/
theorem wilsonDiracChern_phase_diagram {m : ℝ} (hg : ∀ p, wilsonDiracD m p ≠ 0) :
    continuumPauliChern (wilsonDiracD m) =
      (2 * Real.sign m - Real.sign (m + 2) - Real.sign (m - 2)) / 2 := by
  obtain ⟨h1, h2, h3⟩ := (wilsonDiracD_gapped_iff m).mp hg
  rcases lt_or_gt_of_ne h1 with h | h
  · rw [wilsonDiracChern_of_two_lt_abs (lt_abs.mpr (.inr (by linarith))),
      Real.sign_of_neg (by linarith : m < 0), Real.sign_of_neg (by linarith : m + 2 < 0),
      Real.sign_of_neg (by linarith : m - 2 < 0)]
    norm_num
  rcases lt_or_gt_of_ne h2 with h' | h'
  · rw [wilsonDiracChern_of_neg_two_lt_of_neg h h', Real.sign_of_neg h',
      Real.sign_of_pos (by linarith : 0 < m + 2), Real.sign_of_neg (by linarith : m - 2 < 0)]
    norm_num
  rcases lt_or_gt_of_ne h3 with h'' | h''
  · rw [wilsonDiracChern_of_pos_of_lt_two h' h'', Real.sign_of_pos h',
      Real.sign_of_pos (by linarith : 0 < m + 2), Real.sign_of_neg (by linarith : m - 2 < 0)]
    norm_num
  · rw [wilsonDiracChern_of_two_lt_abs (lt_abs.mpr (.inl h'')), Real.sign_of_pos h',
      Real.sign_of_pos (by linarith : 0 < m + 2), Real.sign_of_pos (by linarith : 0 < m - 2)]
    norm_num

/-! ## The charges of the three gap closings -/

private theorem wilson_charge (a b : ℝ) : gapClosingCharge wilsonMassFamily a b =
    continuumPauliChern (wilsonDiracD b) - continuumPauliChern (wilsonDiracD a) := rfl

/-- **Charge minus one at `m = -2`**, where the field has one zero (a remark). -/
theorem wilsonMassFamily_gapClosingCharge_neg_two {a b : ℝ} (ha : a < -2) (hb : -2 < b)
    (hb0 : b < 0) : gapClosingCharge wilsonMassFamily a b = -1 := by
  rw [wilson_charge, wilsonDiracChern_of_neg_two_lt_of_neg hb hb0,
    wilsonDiracChern_of_two_lt_abs (lt_abs.mpr (.inr (by linarith))), sub_zero]

/-- **Charge two at `m = 0`**, where the field has two zeros, `(0, π)` and `(π, 0)`
(a remark). -/
theorem wilsonMassFamily_gapClosingCharge_zero {a b : ℝ} (ha : -2 < a) (ha0 : a < 0) (hb0 : 0 < b)
    (hb : b < 2) : gapClosingCharge wilsonMassFamily a b = 2 := by
  rw [wilson_charge, wilsonDiracChern_of_pos_of_lt_two hb0 hb,
    wilsonDiracChern_of_neg_two_lt_of_neg ha ha0]
  norm_num

/-- **Charge minus one at `m = 2`**, where the field has one zero (a remark). -/
theorem wilsonMassFamily_gapClosingCharge_two {a b : ℝ} (ha0 : 0 < a) (ha : a < 2) (hb : 2 < b) :
    gapClosingCharge wilsonMassFamily a b = -1 := by
  rw [wilson_charge, wilsonDiracChern_of_pos_of_lt_two ha0 ha,
    wilsonDiracChern_of_two_lt_abs (lt_abs.mpr (.inl hb)), zero_sub]

/-! ## A closed circle of slices -/

section Circle

variable {d : ℝ × ℝ × ℝ → Fin 3 → ℝ} {T : ℝ}

/-- **The charges of two complementary arcs add up to zero** if the family has the period `T` in the
parameter. By the definition of the charge the sum telescopes. -/
theorem gapClosingCharge_add_complement (hT : ∀ z p, d (z + T, p) = d (z, p)) (a b : ℝ) :
    gapClosingCharge d a b + gapClosingCharge d b (a + T) = 0 := by
  simp only [gapClosingCharge, sliceChern, hT]
  ring

/-- **Charged gap closings come at least in pairs.** Let the family have the period `T` in the
parameter and a gap at the slices `a < b < a + T`. If the charge between `a` and `b` is not zero,
the gap closes between `a` and `b` and also on the other arc, between `b` and `a + T`. -/
theorem exists_two_zeros_of_gapClosingCharge_ne_zero (hd : ContDiff ℝ 2 d)
    (hx : ∀ z r, d (z, 2 * Real.pi, r) = d (z, 0, r))
    (hy : ∀ z r, d (z, r, 2 * Real.pi) = d (z, r, 0)) (hT : ∀ z p, d (z + T, p) = d (z, p))
    {a b : ℝ} (hab : a < b) (hbT : b < a + T) (ha : ∀ p, d (a, p) ≠ 0) (hb : ∀ p, d (b, p) ≠ 0)
    (h : gapClosingCharge d a b ≠ 0) :
    (∃ z ∈ Ioo a b, ∃ p, d (z, p) = 0) ∧ ∃ z ∈ Ioo b (a + T), ∃ p, d (z, p) = 0 := by
  have h' : gapClosingCharge d b (a + T) ≠ 0 := fun h0 ↦
    h (by simpa [h0] using gapClosingCharge_add_complement hT a b)
  have key {u v : ℝ} (huv : u < v) (hu : ∀ p, d (u, p) ≠ 0) (hv : ∀ p, d (v, p) ≠ 0)
      (hc : gapClosingCharge d u v ≠ 0) : ∃ z ∈ Ioo u v, ∃ p, d (z, p) = 0 := by
    obtain ⟨z, hz, p, hp⟩ := exists_zero_of_gapClosingCharge_ne_zero hd hx hy hc
    rw [uIcc_of_le huv.le] at hz
    exact ⟨z, ⟨hz.1.lt_of_ne fun h0 ↦ hu p (h0 ▸ hp), hz.2.lt_of_ne fun h0 ↦ hv p (h0 ▸ hp)⟩, p, hp⟩
  exact ⟨key hab ha hb h, key hbT hb (fun p ↦ by rw [hT]; exact ha p) h'⟩

end Circle

/-- A three-dimensional band with two nodes on the circle of the third momentum `z`: the
Wilson-Dirac field with the mass `2 + cos z`. -/
def wilsonWeylField (q : ℝ × ℝ × ℝ) : Fin 3 → ℝ := wilsonDiracD (2 + Real.cos q.1) q.2

/-- The two arcs between the slices `z = 0` and `z = π` have the charges `1` and `-1`. -/
theorem wilsonWeyl_gapClosingCharge :
    gapClosingCharge wilsonWeylField 0 Real.pi = 1 ∧
      gapClosingCharge wilsonWeylField Real.pi (0 + 2 * Real.pi) = -1 := by
  have h1 : gapClosingCharge wilsonWeylField 0 Real.pi = 1 := by
    have h : gapClosingCharge wilsonWeylField 0 Real.pi =
        continuumPauliChern (wilsonDiracD (2 + Real.cos Real.pi)) -
          continuumPauliChern (wilsonDiracD (2 + Real.cos 0)) := rfl
    rw [h, Real.cos_pi, Real.cos_zero, wilsonDiracChern_of_pos_of_lt_two (by norm_num)
      (by norm_num), wilsonDiracChern_of_two_lt_abs (lt_abs.mpr (.inl (by norm_num))), sub_zero]
  have h2 := gapClosingCharge_add_complement (d := wilsonWeylField) (T := 2 * Real.pi)
    (fun z p ↦ by simp [wilsonWeylField]) 0 Real.pi
  exact ⟨h1, by linarith⟩

/-- The hypotheses of `exists_two_zeros_of_gapClosingCharge_ne_zero` hold for this field, so it has
a node on each side of the slice `z = π`. -/
theorem wilsonWeyl_exists_two_zeros :
    (∃ z ∈ Ioo 0 Real.pi, ∃ p, wilsonWeylField (z, p) = 0) ∧
      ∃ z ∈ Ioo Real.pi (0 + 2 * Real.pi), ∃ p, wilsonWeylField (z, p) = 0 := by
  have hc : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ ↦ (2 + Real.cos q.1, q.2) := by fun_prop
  have hd : ContDiff ℝ 2 wilsonWeylField := contDiff_wilsonMassFamily.comp hc
  have hx (z r : ℝ) : wilsonWeylField (z, 2 * Real.pi, r) = wilsonWeylField (z, 0, r) :=
    wilsonMassFamily_first_edge (2 + Real.cos z) r
  have hy (z r : ℝ) : wilsonWeylField (z, r, 2 * Real.pi) = wilsonWeylField (z, r, 0) :=
    wilsonMassFamily_second_edge (2 + Real.cos z) r
  have hT (z : ℝ) (p : ℝ × ℝ) : wilsonWeylField (z + 2 * Real.pi, p) = wilsonWeylField (z, p) := by
    simp [wilsonWeylField]
  have h0 (p : ℝ × ℝ) : wilsonWeylField (0, p) ≠ 0 :=
    (wilsonDiracD_gapped_iff (2 + Real.cos 0)).mpr (by rw [Real.cos_zero]; norm_num) p
  have h1 (p : ℝ × ℝ) : wilsonWeylField (Real.pi, p) ≠ 0 :=
    (wilsonDiracD_gapped_iff (2 + Real.cos Real.pi)).mpr (by rw [Real.cos_pi]; norm_num) p
  exact exists_two_zeros_of_gapClosingCharge_ne_zero hd hx hy hT Real.pi_pos
    (by linarith [Real.pi_pos]) h0 h1 (by rw [wilsonWeyl_gapClosingCharge.1]; exact one_ne_zero)

end

end SKEFTHawking.TopologicalBand
