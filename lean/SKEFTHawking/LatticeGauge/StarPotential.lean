import SKEFTHawking.LatticeGauge.CoarseWilson

/-!
# The two vertical plaquettes at a site

With horizontal links held fixed, one anchor contributes two plaquette deficits.
The resulting uniform score interval is sharp even for a common horizontal field.
The rate comparisons below concern the bound obtained from this interval alone.
-/

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace SKEFTHawking.LatticeGauge.CoarseWilson.StarPotential

open GaussianField (FinLatticeSites)
open SKEFTHawking.ADW.FiniteGrassmannCoframe (SU2 minusIdentitySU2)
open SKEFTHawking.ADW.FiniteGrassmannDiracBerezin (su2Haar)
open WilsonSlab

variable {L : ℕ}

private def splice (H z : Field L) : Field L :=
  fun l ↦ if l.dir = 2 then z l else H l

private def deficit (U : Field L) (p : LatticePlaquette 3 L) : ℝ :=
  2 - (plaquetteHolonomy (G := SU2) U p).val.trace.re

/-- Log weight for the outgoing vertical faces at x, with horizontal links from H. -/
def score (βv : ℝ) (x : FinLatticeSites 3 L) (H z : Field L) : ℝ :=
  (-βv) * (deficit (splice H z) ⟨x, 0, 2, by decide⟩ +
    deficit (splice H z) ⟨x, 1, 2, by decide⟩)

theorem continuous_score (βv : ℝ) (x : FinLatticeSites 3 L) :
    Continuous (fun q : Field L × Field L ↦ score βv x q.1 q.2) := by
  have hc : Continuous (fun q : Field L × Field L ↦ splice q.1 q.2) := by
    apply continuous_pi
    intro l
    by_cases h : l.dir = 2
    · simpa [splice, h, Function.comp_def] using (continuous_apply l).comp
        (continuous_snd : Continuous (Prod.snd : Field L × Field L → Field L))
    · simpa [splice, h, Function.comp_def] using (continuous_apply l).comp
        (continuous_fst : Continuous (Prod.fst : Field L × Field L → Field L))
  unfold score deficit plaquetteHolonomy
  fun_prop

theorem measurable_score [Fintype (LatticeLink 3 L)] (βv : ℝ) (x : FinLatticeSites 3 L) :
    Measurable (fun q : Field L × Field L ↦ score βv x q.1 q.2) :=
  (continuous_score βv x).measurable

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

private theorem deficit_bounds (U : Field L) (p : LatticePlaquette 3 L) :
    0 ≤ deficit U p ∧ deficit U p ≤ 4 := by
  let g := plaquetteHolonomy (G := SU2) U p
  let u : unitary M₂ := ⟨g.val, (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1⟩
  have h := (abs_readout_le (u : M₂)).trans (CStarRing.norm_coe_unitary_le_one u)
  rw [readout, Fintype.card_fin, abs_le] at h
  change 0 ≤ 2 - (u : M₂).trace.re ∧ 2 - (u : M₂).trace.re ≤ 4
  push_cast at h
  constructor <;> linarith

theorem score_bounds {βv : ℝ} (hv : 0 ≤ βv) (x : FinLatticeSites 3 L) (H z : Field L) :
    -(8 * βv) ≤ score βv x H z ∧ score βv x H z ≤ 0 := by
  obtain ⟨h₀, h₀'⟩ := deficit_bounds (splice H z) ⟨x, 0, 2, by decide⟩
  obtain ⟨h₁, h₁'⟩ := deficit_bounds (splice H z) ⟨x, 1, 2, by decide⟩
  unfold score
  constructor
  · linarith [mul_le_mul_of_nonneg_left (add_le_add h₀' h₁') hv]
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) (add_nonneg h₀ h₁)

theorem score_one (βv : ℝ) (x : FinLatticeSites 3 L) : score βv x 1 1 = 0 := by
  have h (p : LatticePlaquette 3 L) : deficit (splice 1 1) p = 0 := by
    have he : plaquetteHolonomy (G := SU2) (splice 1 1) p = 1 := by
      simp [plaquetteHolonomy, splice]
    rw [deficit, he]
    change 2 - (1 : M₂).trace.re = 0
    norm_num
  simp [score, h]

private theorem deficit_flip (hL : 2 ≤ L) (x : FinLatticeSites 3 L) (a : Fin 3) (ha : a < 2) :
    deficit (splice 1 (flip x)) ⟨x, a, 2, ha⟩ = 4 := by
  have hs : siteShift 3 L x a ≠ x := by
    intro e
    have h := congrFun e a
    simp [siteShift] at h
    exact Nat.not_dvd_of_pos_of_lt Nat.one_pos hL
      ((ZMod.natCast_eq_zero_iff 1 L).mp (by simpa using h))
  have hi : minusIdentitySU2⁻¹ = minusIdentitySU2 := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    change (-1 : M₂) * (-1) = 1
    simp
  have he : plaquetteHolonomy (G := SU2) (splice 1 (flip x)) ⟨x, a, 2, ha⟩ =
      minusIdentitySU2 := by
    simp [plaquetteHolonomy, LatticePlaquette.boundaryLinks, splice, flip, ha.ne, hs, hi]
  rw [deficit, he]
  change 2 - (-1 : M₂).trace.re = 4
  norm_num

/-- The same single link flip saturates both deficits, including on a size-two torus. -/
theorem score_flip (hL : 2 ≤ L) (βv : ℝ) (x : FinLatticeSites 3 L) :
    score βv x 1 (flip x) = -(8 * βv) := by
  rw [score, deficit_flip hL, deficit_flip hL]
  ring

/-- Exact cost of a uniform lower bound over the two fields. This says nothing about
optimality of any coupling that uses such a bound. -/
theorem lower_bound_iff (hL : 2 ≤ L) {βv : ℝ} (hv : 0 ≤ βv)
    (x : FinLatticeSites 3 L) (B : ℝ) :
    (∀ H z, -B ≤ score βv x H z) ↔ 8 * βv ≤ B := by
  constructor
  · intro h
    have he := h 1 (flip x)
    rwa [score_flip hL, neg_le_neg_iff] at he
  · intro h H z
    exact (neg_le_neg h).trans (score_bounds hv x H z).1

/-- Arbitrary fixed field translations preserve the base product measure. -/
theorem haar_mul [Fintype (LatticeLink 3 L)] (g : Field L) :
    MeasurePreserving (g * ·) (Measure.pi fun _ : LatticeLink 3 L ↦ su2Haar)
      (Measure.pi fun _ : LatticeLink 3 L ↦ su2Haar) :=
  measurePreserving_mul_left _ g

theorem rate_lt_eighth (βv : ℝ) :
    1 - Real.exp (-(8 * βv)) < 1 / 8 ↔ βv < Real.log (8 / 7) / 8 := by
  rw [Real.exp_neg, inv_eq_one_div]
  conv_rhs => rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 8), ← Real.exp_lt_exp,
    Real.exp_log (by norm_num : (0 : ℝ) < 8 / 7), mul_comm βv]
  have := Real.exp_pos (8 * βv)
  constructor <;> intro h <;> field_simp at * <;> linarith

theorem rate_le_sixteenth (βv : ℝ) :
    1 - Real.exp (-(8 * βv)) ≤ 1 / 16 ↔ βv ≤ Real.log (16 / 15) / 8 := by
  rw [Real.exp_neg, inv_eq_one_div]
  conv_rhs => rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8), ← Real.exp_le_exp,
    Real.exp_log (by norm_num : (0 : ℝ) < 16 / 15), mul_comm βv]
  have := Real.exp_pos (8 * βv)
  constructor <;> intro h <;> field_simp at * <;> linarith

end SKEFTHawking.LatticeGauge.CoarseWilson.StarPotential
