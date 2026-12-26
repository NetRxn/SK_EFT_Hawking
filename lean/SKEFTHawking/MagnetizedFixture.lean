import SKEFTHawking.MagnetizedCap
import SKEFTHawking.MagnetizedShooting

/-!
# The finite-layer fixture and its regular vacuum cap

The seed uses the larger quadratic root and the comoving boost coefficient
`(1 + v²) k / v`. The two finite-width populations use the frozen decimal cutoff law of
issue 258, interpreted over the reals. Source normalization is per unit rest mass.
-/

noncomputable section

namespace SKEFTHawking.MagnetizedCore
namespace Fixture

def x₀ : ℝ := 1 / 70
def Λ₀ : ℝ := 1 + x₀ ^ 2
def v : ℝ := 3 * x₀ / Λ₀ ^ 3
def A : ℝ := (1 + v ^ 2) / (30 * v)
def F : ℝ := v / 30
def H : ℝ := Real.sqrt 15 / 2 * Λ₀ ^ 3
def b : ℝ := 2 * x₀ ^ 2 / H
def d : ℝ := (1 - 3 * x₀ ^ 2) / H
def M : ℝ := 2 * (A + F + d)
def Q : ℝ := A * F + (A + F) * d + 1 / 900 + 16 / 135
def U : ℝ := (-M + Real.sqrt (M ^ 2 - 12 * Q)) / 6
def density : ℝ := 2 * (b - U - F)
def pressure : ℝ := 2 * U + A - 2 * b
def ratio : ℝ := pressure / density
def γ : ℝ := 1 / Real.sqrt (1 - 2 * ratio)
def boost : ℝ := 1 / Real.sqrt (1 - v ^ 2)
def z₀ : ℝ := γ * Real.sqrt ratio
def beamL (plus : Bool) : ℝ := boost * (v * γ + if plus then z₀ else -z₀)
def κ₀ : ℝ := -(8 * Real.sqrt 15 / 45) * γ / (boost * density)

/-- Positive deficit in the cutoff `Y - deficit / Y` for each angular population. The leading
factor is the layer scale `δ = 10⁻⁴`. These decimals define the fixture. No theorem derives
them from the reduced thin-layer model. -/
def deficit (plus : Bool) : ℝ :=
  (1 / 10000) * ((if plus then 4.3354820843217015 else 2.7034932903497975) +
    (if plus then 0.2442223290 else 0.1470764202) * 0.01125 - 0.6369914156275218)

private def Within (x lo hi : ℝ) := lo ≤ x ∧ x ≤ hi

private theorem mul_bounds {x y a b c d : ℝ} (h : Within x a b) (j : Within y c d)
    (ha : 0 ≤ a) (hc : 0 ≤ c) : Within (x * y) (a * c) (b * d) :=
  ⟨mul_le_mul h.1 j.1 hc (ha.trans h.1),
    mul_le_mul h.2 j.2 (hc.trans j.1) (ha.trans (h.1.trans h.2))⟩


private theorem sqrt_bounds {x a b c d : ℝ} (h : Within x a b) (ha : c ^ 2 ≤ a)
    (hb : b ≤ d ^ 2) (hd : 0 ≤ d) : Within (Real.sqrt x) c d :=
  ⟨Real.le_sqrt_of_sq_le (ha.trans h.1), Real.sqrt_le_iff.mpr ⟨hd, h.2.trans hb⟩⟩

private theorem reference_bounds :
    Within density 0.639 0.641 ∧ Within ratio 0.212 0.216 := by
  have hs := sqrt_bounds (x := 15) (a := 15) (b := 15) (c := 3.87298) (d := 3.87299)
    ⟨le_rfl, le_rfl⟩ (by norm_num) (by norm_num) (by norm_num)
  have hH : Within H 1.93767 1.93769 := by
    unfold H Λ₀ x₀ Within
    constructor <;> linarith only [hs.1, hs.2]
  have hHp : 0 < H := lt_of_lt_of_le (by norm_num) hH.1
  have hb : Within b 0.000210 0.000211 := by
    unfold b Within
    rw [le_div_iff₀ hHp, div_le_iff₀ hHp]
    unfold x₀
    constructor <;> linarith only [hH.1, hH.2]
  have hd : Within d 0.51576 0.51578 := by
    unfold d Within
    rw [le_div_iff₀ hHp, div_le_iff₀ hHp]
    unfold x₀
    constructor <;> linarith only [hH.1, hH.2]
  have hA : Within A 0.779681 0.779683 := by norm_num [Within, A, v, Λ₀, x₀]
  have hF : Within F 0.001427 0.001429 := by norm_num [Within, F, v, Λ₀, x₀]
  have hM : Within M 2.59373 2.59379 := by
    unfold M Within
    constructor <;> linarith only [hA.1,hA.2,hF.1,hF.2,hd.1,hd.2]
  have hAF : Within (A + F) 0.781108 0.781112 :=
    ⟨by linarith only [hA.1,hF.1], by linarith only [hA.2,hF.2]⟩
  have h₁ := mul_bounds hA hF (by norm_num) (by norm_num)
  have h₂ := mul_bounds hAF hd (by norm_num) (by norm_num)
  have hQ : Within Q 0.52360 0.52363 := by
    unfold Q Within
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  have hmm := mul_bounds hM hM (by norm_num) (by norm_num)
  have hdisc : Within (M ^ 2 - 12 * Q) 0.4438 0.4446 := by
    constructor <;> nlinarith only [hmm.1,hmm.2,hQ.1,hQ.2]
  have hs' := sqrt_bounds (c := 0.6661) (d := 0.6668) hdisc (by norm_num) (by norm_num)
    (by norm_num)
  have hU : Within U (-0.3213) (-0.3211) := by
    unfold U Within
    constructor <;> linarith only [hM.1,hM.2,hs'.1,hs'.2]
  have hρ : Within density 0.639 0.641 := by
    unfold density Within
    constructor <;> linarith only [hb.1,hb.2,hU.1,hU.2,hF.1,hF.2]
  have hp : Within pressure 0.1366 0.1371 := by
    unfold pressure Within
    constructor <;> linarith only [hU.1,hU.2,hA.1,hA.2,hb.1,hb.2]
  refine ⟨hρ, ?_⟩
  unfold ratio Within
  have hρp : 0 < density := lt_of_lt_of_le (by norm_num) hρ.1
  rw [le_div_iff₀ hρp, div_le_iff₀ hρp]
  constructor <;> linarith only [hρ.1,hρ.2,hp.1,hp.2]

/-- Both angular populations have `|beamL| ≥ 0.53`, and the fixture charge ratio has
`|κ₀| ≤ 1.49`. -/
theorem beam_ranges (plus : Bool) : 0.53 ≤ |beamL plus| ∧ |κ₀| ≤ 1.49 := by
  obtain ⟨hρ, hr⟩ := reference_bounds
  have hv : Within v 0.042 0.043 := by norm_num [Within, v, Λ₀, x₀]
  have hg₁ : Within (1 - 2 * ratio) 0.568 0.576 :=
    ⟨by linarith only [hr.2], by linarith only [hr.1]⟩
  have hg₂ := sqrt_bounds (c := 0.753) (d := 0.76) hg₁ (by norm_num) (by norm_num) (by norm_num)
  have hg : Within γ 1.315 1.329 := by
    unfold γ Within
    have hpos : 0 < Real.sqrt (1 - 2 * ratio) := lt_of_lt_of_le (by norm_num) hg₂.1
    rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
    constructor <;> linarith only [hg₂.1,hg₂.2]
  have hβ₁ : Within (1 - v ^ 2) 0.998 1 := by norm_num [Within, v, Λ₀, x₀]
  have hβ₂ := sqrt_bounds (c := 0.998) (d := 1) hβ₁ (by norm_num) (by norm_num) (by norm_num)
  have hβ : Within boost 1 1.003 := by
    unfold boost Within
    have hpos : 0 < Real.sqrt (1 - v ^ 2) := lt_of_lt_of_le (by norm_num) hβ₂.1
    rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
    constructor <;> linarith only [hβ₂.1,hβ₂.2]
  have hz := mul_bounds hg (sqrt_bounds (c := 0.46) (d := 0.465) hr (by norm_num)
    (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  change Within z₀ _ _ at hz
  have hvg := mul_bounds hv hg (by norm_num) (by norm_num)
  constructor
  · unfold beamL
    rw [abs_mul, abs_of_nonneg (by linarith only [hβ.1] : 0 ≤ boost)]
    apply le_trans _ (mul_le_mul_of_nonneg_right hβ.1 (abs_nonneg _))
    cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    · exact le_trans (by linarith only [hz.1,hvg.2] : 0.53 ≤ -(v * γ + -z₀)) (neg_le_abs _)
    · exact le_trans (by linarith only [hz.1,hvg.1]) (le_abs_self _)
  · have hden := mul_bounds hβ hρ (by norm_num) (by norm_num)
    have hdenpos : 0 < boost * density := lt_of_lt_of_le (by norm_num) hden.1
    have hs : Real.sqrt 15 ≤ 3.873 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hn := mul_le_mul hs hg.2 (by linarith only [hg.1]) (by norm_num)
    rw [κ₀, abs_div, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 8 * Real.sqrt 15 / 45),
      abs_of_nonneg (by linarith only [hg.1] : 0 ≤ γ), abs_of_pos hdenpos, div_le_iff₀ hdenpos]
    linarith only [hn,hden.1]

/-- Whole-box, whole-band cap exclusion for the frozen fixture. Angular tangent offset is
`η/1000` with `|η| ≤ 1`. The result is uniform in axial momentum, including its reflection. -/
theorem full_cap_gap {p : Triple} (hp : p ∈ inputBox) (plus : Bool) {η t : ℝ}
    (hη : |η| ≤ 1) (Z : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) :
    let L := beamL plus + η / 1000
    let Y := Real.sqrt (1 + L ^ 2 + Z ^ 2)
    Y - deficit plus / Y <
      Real.sqrt (capEnergySq (x₀ * (1 + p 1)) (κ₀ * (1 + p 2)) L Z t) := by
  obtain ⟨hL, hκ⟩ := beam_ranges plus
  have h₁ := (mem_inputBox_iff p).mp hp 1
  have h₂ := (mem_inputBox_iff p).mp hp 2
  change |p 1 - (-0.00023012459579167387)| ≤ 1 / 100000 at h₁
  change |p 2 - (-0.00012242223634395012)| ≤ 1 / 100000 at h₂
  obtain ⟨h₁a,h₁b⟩ := abs_le.mp h₁
  obtain ⟨h₂a,h₂b⟩ := abs_le.mp h₂
  apply cap_cutoff_gap
  · rw [abs_le]
    unfold x₀
    constructor <;> linarith
  · rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + p 2)]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 + p 2 ≤ 1 by linarith) (abs_nonneg κ₀)]
  · have h := abs_sub_le (beamL plus) (beamL plus + η / 1000) 0
    simp [abs_div] at h
    linarith
  · exact ht
  · exact ht₁
  · cases plus <;> norm_num [deficit]

/-- For every input in the box, both angular populations, every angular offset `|η| ≤ 1`, every
axial and radial momentum and every radius `0 < t ≤ 1`, the Killing energy in the cap fields
exceeds the cutoff. Hence no particle of the fixture's law is present there. The axis `t = 0`
is not included. -/
theorem empty_cap {p : Triple} (hp : p ∈ inputBox) (plus : Bool) {η t : ℝ}
    (hη : |η| ≤ 1) (Z s : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) :
    let x := x₀ * (1 + p 1)
    let κ := κ₀ * (1 + p 2)
    let L := beamL plus + η / 1000
    let Y := Real.sqrt (1 + L ^ 2 + Z ^ 2)
    let N := capLapse x t
    Y - deficit plus / Y < killingEnergy N (t / N) N 0 0 (capPotential x t) κ L Z s := by
  dsimp only
  apply (full_cap_gap hp plus hη Z ht ht₁).trans_le
  have hn (x : ℝ) : 0 < capLapse x t := by unfold capLapse; positivity
  apply Real.sqrt_le_iff.mpr
  constructor
  · simp only [killingEnergy, zero_mul, mul_zero, sub_zero]
    exact mul_nonneg (hn _).le (Real.sqrt_nonneg _)
  · rw [cap_mass_shell ht]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

end Fixture
end SKEFTHawking.MagnetizedCore
