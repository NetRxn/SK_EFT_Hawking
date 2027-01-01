import SKEFTHawking.TopologicalBand.ChernInteger

/-!
# The charge of a gap closing in a two-band family

Let `d (z, p₁, p₂)` be a `C²` family of two-band fields over the momentum chart `[0, 2π]²`, with
equal values on opposite edges of the chart. The parameter `z` can be a third momentum or a
coupling. If the slices `z = a` and `z = b` have a gap, the charge between them is the Chern number
of the slice `b` minus the Chern number of the slice `a`. The sign is that of the occupied band, and
for a node `d ≈ (p₁, p₂, z)` the charge is `-1`.

* `exists_int_eq_gapClosingCharge`: the charge is an integer.
* `gapClosingCharge_eq_of_slices`: if the gap closes only at `z = z₀`, the charge does not depend on
  the two slices below and above `z₀`.
* `exists_zero_of_gapClosingCharge_ne_zero`: a nonzero charge forces a zero of `d` between the
  slices.
* `gapClosingCharge_add_eq`: a perturbation that is smaller than `d` on the two slices does not
  change the charge, whatever it does between them. So the gap closing cannot be removed by it
  (`exists_zero_of_perturbation`).
* `haldane_gapClosingCharge_upper`, `haldane_gapClosingCharge_lower`: the Haldane field with the
  mass as parameter has the charges `1` and `-1` at its two critical masses.

## Scope

Two bands and `C²` regularity in all three variables. The charge belongs to the slice `z = z₀`: if
several nodes sit in this slice, it is the total for the slice. The relation to the degree of
`d / ‖d‖` on a small sphere about a single node is not proved here, so the value `-1` for the node
`d ≈ (p₁, p₂, z)` is a remark on the sign convention and not a theorem of this file. The statements
are standard (G. E. Volovik, The Universe in a Helium Droplet, Oxford 2003), and no novelty is
claimed.
-/

namespace SKEFTHawking.TopologicalBand

open Matrix Set SKEFTHawking.GrapheneBand SKEFTHawking.Topological

noncomputable section

/-! ## Two gapped fields with the same Chern number -/

/-- **Stability of the Chern number.** If `e` is smaller than `d` at every point in the Euclidean
norm, then `d + e` and `d` have the same Chern number. -/
theorem continuumPauliChern_add_eq {d e : ℝ × ℝ → Fin 3 → ℝ} (hd : ContDiff ℝ 2 d)
    (he : ContDiff ℝ 2 e) (hdx : ∀ r, d (2 * Real.pi, r) = d (0, r))
    (hdy : ∀ r, d (r, 2 * Real.pi) = d (r, 0)) (hex : ∀ r, e (2 * Real.pi, r) = e (0, r))
    (hey : ∀ r, e (r, 2 * Real.pi) = e (r, 0)) (hlt : ∀ p, dNormSq (e p) < dNormSq (d p)) :
    continuumPauliChern (fun p ↦ d p + e p) = continuumPauliChern d := by
  have h := continuumPauliChern_homotopy (fun q ↦ d q.2 + q.1 • e q.2)
    ((hd.comp contDiff_snd).add (contDiff_fst.smul (he.comp contDiff_snd)))
    (fun t ht p h0 ↦ ?_) (fun s r ↦ by simp only [hdx, hex]) (fun s r ↦ by simp only [hdy, hey])
  · simpa using h.symm
  · have hi (i : Fin 3) : d p i = -(t * e p i) := by
      have := congrFun h0 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      linarith
    have hs : dNormSq (d p) = t ^ 2 * dNormSq (e p) := by
      simp only [dNormSq, hi]
      ring
    have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2
    have := mul_le_mul_of_nonneg_right ht2 (dNormSq_nonneg (e p))
    linarith [hlt p]

/-! ## The charge between two slices -/

/-- The Chern number of the slice at parameter `z`. -/
def sliceChern (d : ℝ × ℝ × ℝ → Fin 3 → ℝ) (z : ℝ) : ℝ := continuumPauliChern fun p ↦ d (z, p)

/-- The charge between the slices `a` and `b`: the Chern number at `b` minus that at `a`. The sign
is that of the occupied band, and for a node `d ≈ (p₁, p₂, z)` the charge is `-1` (a remark on the
convention, not proved here). -/
def gapClosingCharge (d : ℝ × ℝ × ℝ → Fin 3 → ℝ) (a b : ℝ) : ℝ := sliceChern d b - sliceChern d a

section Family

variable {d : ℝ × ℝ × ℝ → Fin 3 → ℝ}

private theorem contDiff_slice (hd : ContDiff ℝ 2 d) (z : ℝ) : ContDiff ℝ 2 fun p ↦ d (z, p) :=
  hd.comp (contDiff_const.prodMk contDiff_id)

/-- The Chern number of a slice does not change as long as the gap stays open. -/
theorem sliceChern_eq_of_gapped (hd : ContDiff ℝ 2 d)
    (hx : ∀ z r, d (z, 2 * Real.pi, r) = d (z, 0, r))
    (hy : ∀ z r, d (z, r, 2 * Real.pi) = d (z, r, 0)) {a b : ℝ}
    (hg : ∀ z ∈ uIcc a b, ∀ p, d (z, p) ≠ 0) : sliceChern d a = sliceChern d b := by
  have hc : ContDiff ℝ 2 fun q : ℝ × ℝ × ℝ ↦ (a + q.1 * (b - a), q.2) := by fun_prop
  have h := continuumPauliChern_homotopy (fun q ↦ d (a + q.1 * (b - a), q.2)) (hd.comp hc)
    (fun t ht p ↦ hg _ ?_ p) (fun s r ↦ hx _ r) (fun s r ↦ hy _ r)
  · simpa [sliceChern] using h
  · rw [mem_uIcc]
    rcases le_total a b with hab | hab
    · left
      constructor <;> nlinarith [ht.1, ht.2]
    · right
      constructor <;> nlinarith [ht.1, ht.2]

/-- **The charge is an integer** if the gap is open on the two slices. No gap is assumed between
them. -/
theorem exists_int_eq_gapClosingCharge (hd : ContDiff ℝ 2 d)
    (hx : ∀ z r, d (z, 2 * Real.pi, r) = d (z, 0, r))
    (hy : ∀ z r, d (z, r, 2 * Real.pi) = d (z, r, 0)) {a b : ℝ}
    (ha : ∀ p, d (a, p) ≠ 0) (hb : ∀ p, d (b, p) ≠ 0) :
    ∃ n : ℤ, gapClosingCharge d a b = n := by
  obtain ⟨m, hm⟩ :=
    exists_int_eq_continuumPauliChern_of_edges (contDiff_slice hd a) ha (hx a) (hy a)
  obtain ⟨n, hn⟩ :=
    exists_int_eq_continuumPauliChern_of_edges (contDiff_slice hd b) hb (hx b) (hy b)
  exact ⟨n - m, by rw [gapClosingCharge, sliceChern, sliceChern, hm, hn]; push_cast; rfl⟩

/-- **The charge belongs to the slice `z₀`.** If on `[a, b]` the gap closes at most at `z = z₀`, all
pairs of slices, one below and one above `z₀`, give the same charge. -/
theorem gapClosingCharge_eq_of_slices (hd : ContDiff ℝ 2 d)
    (hx : ∀ z r, d (z, 2 * Real.pi, r) = d (z, 0, r))
    (hy : ∀ z r, d (z, r, 2 * Real.pi) = d (z, r, 0)) {a b z₀ : ℝ}
    (hg : ∀ z ∈ Icc a b, z ≠ z₀ → ∀ p, d (z, p) ≠ 0) {u u' v v' : ℝ} (hu : u ∈ Ico a z₀)
    (hu' : u' ∈ Ico a z₀) (hv : v ∈ Ioc z₀ b) (hv' : v' ∈ Ioc z₀ b) :
    gapClosingCharge d u v = gapClosingCharge d u' v' := by
  have h0 : a ≤ z₀ ∧ z₀ ≤ b := ⟨hu.1.trans hu.2.le, hv.1.le.trans hv.2⟩
  have h1 : sliceChern d u = sliceChern d u' := by
    refine sliceChern_eq_of_gapped hd hx hy fun z hz ↦ ?_
    have hm : z ∈ Ico a z₀ := ordConnected_Ico.uIcc_subset hu hu' hz
    exact hg z ⟨hm.1, hm.2.le.trans h0.2⟩ hm.2.ne
  have h2 : sliceChern d v = sliceChern d v' := by
    refine sliceChern_eq_of_gapped hd hx hy fun z hz ↦ ?_
    have hm : z ∈ Ioc z₀ b := ordConnected_Ioc.uIcc_subset hv hv' hz
    exact hg z ⟨h0.1.trans hm.1.le, hm.2⟩ hm.1.ne'
  rw [gapClosingCharge, gapClosingCharge, h1, h2]

/-- **A nonzero charge forces a gap closing** between the two slices. -/
theorem exists_zero_of_gapClosingCharge_ne_zero (hd : ContDiff ℝ 2 d)
    (hx : ∀ z r, d (z, 2 * Real.pi, r) = d (z, 0, r))
    (hy : ∀ z r, d (z, r, 2 * Real.pi) = d (z, r, 0)) {a b : ℝ}
    (h : gapClosingCharge d a b ≠ 0) : ∃ z ∈ uIcc a b, ∃ p, d (z, p) = 0 := by
  by_contra! hg
  exact h (sub_eq_zero.mpr (sliceChern_eq_of_gapped hd hx hy hg).symm)

variable {e : ℝ × ℝ × ℝ → Fin 3 → ℝ}

/-- **Stability of the charge.** If the perturbation `e` is smaller than `d` in the Euclidean norm
at every point of the two slices, it does not change the charge. Its size between the slices does
not matter. -/
theorem gapClosingCharge_add_eq (hd : ContDiff ℝ 2 d)
    (hx : ∀ z r, d (z, 2 * Real.pi, r) = d (z, 0, r))
    (hy : ∀ z r, d (z, r, 2 * Real.pi) = d (z, r, 0)) (he : ContDiff ℝ 2 e)
    (hex : ∀ z r, e (z, 2 * Real.pi, r) = e (z, 0, r))
    (hey : ∀ z r, e (z, r, 2 * Real.pi) = e (z, r, 0)) {a b : ℝ}
    (ha : ∀ p, dNormSq (e (a, p)) < dNormSq (d (a, p)))
    (hb : ∀ p, dNormSq (e (b, p)) < dNormSq (d (b, p))) :
    gapClosingCharge (fun q ↦ d q + e q) a b = gapClosingCharge d a b := by
  have h (z : ℝ) (hz : ∀ p, dNormSq (e (z, p)) < dNormSq (d (z, p))) :
      sliceChern (fun q ↦ d q + e q) z = sliceChern d z :=
    continuumPauliChern_add_eq (contDiff_slice hd z) (contDiff_slice he z) (hx z) (hy z) (hex z)
      (hey z) hz
  rw [gapClosingCharge, gapClosingCharge, h a ha, h b hb]

/-- **A charged gap closing cannot be removed by a small perturbation.** If the charge of `d` is not
zero and `e` is smaller than `d` on the two slices, then `d + e` has a zero between them. -/
theorem exists_zero_of_perturbation (hd : ContDiff ℝ 2 d)
    (hx : ∀ z r, d (z, 2 * Real.pi, r) = d (z, 0, r))
    (hy : ∀ z r, d (z, r, 2 * Real.pi) = d (z, r, 0)) (he : ContDiff ℝ 2 e)
    (hex : ∀ z r, e (z, 2 * Real.pi, r) = e (z, 0, r))
    (hey : ∀ z r, e (z, r, 2 * Real.pi) = e (z, r, 0)) {a b : ℝ}
    (ha : ∀ p, dNormSq (e (a, p)) < dNormSq (d (a, p)))
    (hb : ∀ p, dNormSq (e (b, p)) < dNormSq (d (b, p))) (h : gapClosingCharge d a b ≠ 0) :
    ∃ z ∈ uIcc a b, ∃ p, d (z, p) + e (z, p) = 0 :=
  exists_zero_of_gapClosingCharge_ne_zero (hd.add he) (fun z r ↦ by simp only [hx, hex])
    (fun z r ↦ by simp only [hy, hey])
    (by rwa [gapClosingCharge_add_eq hd hx hy he hex hey ha hb])

end Family

/-! ## The Haldane field with the mass as parameter -/

/-- The Haldane field with unit hoppings and phase `π / 2`, as a family in the mass `z`. -/
def haldaneMassFamily (q : ℝ × ℝ × ℝ) : Fin 3 → ℝ := haldaneD 1 1 (Real.pi / 2) q.1 q.2

/-- The family is smooth in the mass and the momenta. -/
theorem contDiff_haldaneMassFamily : ContDiff ℝ 2 haldaneMassFamily := by
  have he : haldaneMassFamily =
      fun q ↦ haldaneD 1 1 (Real.pi / 2) 0 q.2 + q.1 • (![0, 0, 1] : Fin 3 → ℝ) := by
    funext q i
    fin_cases i <;> simp [haldaneMassFamily, haldaneD]
    ring
  rw [he]
  exact (((contDiff_haldane_chart_field 0).of_le le_top).comp contDiff_snd).add
    (contDiff_fst.smul contDiff_const)

/-- The family agrees on the edges `p₁ = 0` and `p₁ = 2π`. -/
theorem haldaneMassFamily_first_edge (z r : ℝ) :
    haldaneMassFamily (z, 2 * Real.pi, r) = haldaneMassFamily (z, 0, r) := by
  simpa [haldaneMassFamily] using haldaneD_add_periods z (0, r) 1 0

/-- The family agrees on the edges `p₂ = 0` and `p₂ = 2π`. -/
theorem haldaneMassFamily_second_edge (z r : ℝ) :
    haldaneMassFamily (z, r, 2 * Real.pi) = haldaneMassFamily (z, r, 0) := by
  simpa [haldaneMassFamily] using haldaneD_add_periods z (r, 0) 0 1

/-- The gap closes exactly at the two critical masses `± 3 √3`. -/
theorem haldaneMassFamily_gapped_iff (z : ℝ) :
    (∀ p, haldaneMassFamily (z, p) ≠ 0) ↔ z ≠ 3 * √3 ∧ z ≠ -(3 * √3) := by
  change (∀ p, haldaneD 1 1 (Real.pi / 2) z p ≠ 0) ↔ _
  rw [haldaneD_gap_iff one_ne_zero, Real.sin_pi_div_two, mul_one, mul_one, sub_ne_zero]
  exact and_congr_right' (not_congr add_eq_zero_iff_eq_neg)

private theorem sliceChern_inside {z : ℝ} (hz : |z| < 3 * √3) :
    sliceChern haldaneMassFamily z = -1 := haldanePauliChern_of_abs_lt hz

private theorem sliceChern_outside {z : ℝ} (hz : 3 * √3 < |z|) :
    sliceChern haldaneMassFamily z = 0 := haldanePauliChern_of_lt_abs hz

/-- **Charge one.** At the critical mass `3 √3` the Haldane family has the charge `1`, for every
slice `a` inside the topological window and every slice `b` above it. -/
theorem haldane_gapClosingCharge_upper {a b : ℝ} (ha : |a| < 3 * √3) (hb : 3 * √3 < b) :
    gapClosingCharge haldaneMassFamily a b = 1 := by
  rw [gapClosingCharge, sliceChern_inside ha, sliceChern_outside (hb.trans_le (le_abs_self b))]
  norm_num

/-- **Charge minus one.** At the critical mass `-3 √3` the Haldane family has the charge `-1`. -/
theorem haldane_gapClosingCharge_lower {a b : ℝ} (ha : a < -(3 * √3)) (hb : |b| < 3 * √3) :
    gapClosingCharge haldaneMassFamily a b = -1 := by
  have ha' : 3 * √3 < |a| := lt_abs.mpr (Or.inr (by linarith))
  rw [gapClosingCharge, sliceChern_inside hb, sliceChern_outside ha']
  norm_num

/-- **The upper gap closing of the Haldane family is stable.** Every `C²` perturbation that agrees
on opposite edges and is smaller than the field on the slices `0` and `6` leaves a zero between
them. -/
theorem haldane_perturbed_zero {e : ℝ × ℝ × ℝ → Fin 3 → ℝ} (he : ContDiff ℝ 2 e)
    (hex : ∀ z r, e (z, 2 * Real.pi, r) = e (z, 0, r))
    (hey : ∀ z r, e (z, r, 2 * Real.pi) = e (z, r, 0))
    (h0 : ∀ p, dNormSq (e (0, p)) < dNormSq (haldaneMassFamily (0, p)))
    (h6 : ∀ p, dNormSq (e (6, p)) < dNormSq (haldaneMassFamily (6, p))) :
    ∃ z ∈ Icc (0 : ℝ) 6, ∃ p, haldaneMassFamily (z, p) + e (z, p) = 0 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hc : gapClosingCharge haldaneMassFamily 0 6 = 1 :=
    haldane_gapClosingCharge_upper (by rw [abs_zero]; positivity)
      (by nlinarith [Real.sqrt_nonneg 3])
  rw [← uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)]
  exact exists_zero_of_perturbation contDiff_haldaneMassFamily haldaneMassFamily_first_edge
    haldaneMassFamily_second_edge he hex hey h0 h6 (by rw [hc]; exact one_ne_zero)

/-- A perturbation that satisfies the hypotheses and can be large between the slices:
`e (z, p) = z (6 - z) g(p)` with any `C²` field `g` that agrees on opposite edges. -/
example {g : ℝ × ℝ → Fin 3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hx : ∀ r, g (2 * Real.pi, r) = g (0, r)) (hy : ∀ r, g (r, 2 * Real.pi) = g (r, 0)) :
    ∃ z ∈ Icc (0 : ℝ) 6, ∃ p, haldaneMassFamily (z, p) + (z * (6 - z)) • g p = 0 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs : 0 < √(3 : ℝ) := by positivity
  have hpos (z : ℝ) (h : z ≠ 3 * √3 ∧ z ≠ -(3 * √3)) (p : ℝ × ℝ) :
      0 < dNormSq (haldaneMassFamily (z, p)) :=
    Real.sqrt_pos.mp (blochPauli_gap_pos _ ((haldaneMassFamily_gapped_iff z).mpr h p))
  refine haldane_perturbed_zero (e := fun q ↦ (q.1 * (6 - q.1)) • g q.2) ?_
    (fun z r ↦ by simp only [hx]) (fun z r ↦ by simp only [hy]) (fun p ↦ ?_) fun p ↦ ?_
  · exact (contDiff_fst.mul (contDiff_const.sub contDiff_fst)).smul (hg.comp contDiff_snd)
  · have h := hpos 0 ⟨by nlinarith, by nlinarith⟩ p
    simpa [dNormSq] using h
  · have h := hpos 6 ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩ p
    simpa [dNormSq] using h

end

end SKEFTHawking.TopologicalBand
