import Mathlib

/-!
# Free fall when fermions and bosons couple to different parts of the metric

After vestigial order the metric is `g = e e + g̃`, where `e` is the mean tetrad and `g̃` comes
from its correlations. Fermions couple to the part `e e` and bosons to all of `g`
(arXiv:2312.09435, equations (21) and (22)). The source concludes that the equivalence principle
can be violated and gives no size.

**Model.** This file works out the free fall of composite bodies in a weak static field. Each
kind responds to the potential of its own metric, taken relative to the background of that metric.
The potential of the fermions is `(1 - δ)` times that of the bosons (`share`). Let `s` be the
relative change of the rest energy of a body per unit potential of the fermions. It is the
fraction of the energy that is in fermions, up to factors of order one from internal stresses. The
body then falls with acceleration `g (1 - δ s)`.

**Values of `δ`.** If the tetrad part is a constant multiple of `g`, then `δ = 0`, however large
`g̃` is (`share_of_proportional`). The limit `δ = 1` describes fermions that do not respond to the
field. In the vestigial phase itself the mean tetrad is zero and fermions have no metric, so the
model does not derive `δ = 1` there.

The limits below assume `δ ≥ 0`, so that fermions fall no faster than bosons, and
`δ (s₁ + s₂) < 2`.

## Results

- `eotvos_acceleration`: the Eötvös ratio of two bodies is `2δ(s₂ - s₁) / (2 - δ(s₁ + s₂))`.
- `eotvos_of_no_fermion_response`: if fermions do not respond, a body of bosons and one of
  fermions have ratio `2`, the largest value for two non-negative accelerations
  (`eotvos_le_two`).
- `le_abs_eotvos`: the ratio is at least `δ |s₁ - s₂|` in size.
- `share_le`: a measured limit on the ratio limits `δ`. With a limit of `1e-14` and fractions
  assumed to differ by `1e-3`, `share_le_microscope` gives `δ ≤ 1e-11`.
- `exists_share_below`, `le_abs_eotvos_one`: a null result bounds `δ` and cannot show that it is
  zero. It does exclude `δ = 1` if the fractions differ by `1e-3`.
-/

namespace SKEFTHawking.VestigialFreeFall

/-- Share of the potential that acts on bosons only. `hF` and `hB` are the perturbations of the
time components of the two metrics, and `cF` and `cB` their backgrounds. -/
noncomputable def share (hF cF hB cB : ℝ) : ℝ := 1 - (hF / cF) / (hB / cB)

/-- If the tetrad part is a constant multiple of the metric, fermions and bosons fall alike. -/
theorem share_of_proportional {k h c : ℝ} (hk : k ≠ 0) (hh : h ≠ 0) (hc : c ≠ 0) :
    share (k * h) (k * c) h c = 0 := by
  unfold share; field_simp; ring

/-- Acceleration of a body with fermion fraction `s`, in a field `g` of which the share `δ` acts
on bosons only. -/
noncomputable def acceleration (g δ s : ℝ) : ℝ := g * (1 - δ * s)

/-- The Eötvös ratio of two accelerations. -/
noncomputable def eotvos (a₁ a₂ : ℝ) : ℝ := 2 * (a₁ - a₂) / (a₁ + a₂)

/-- A ratio of non-negative accelerations is at most `2` in size. -/
theorem eotvos_le_two {a₁ a₂ : ℝ} (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) : |eotvos a₁ a₂| ≤ 2 := by
  rcases (add_nonneg h₁ h₂).eq_or_lt with h | h
  · simp [eotvos, ← h]
  · have hd : |a₁ - a₂| ≤ a₁ + a₂ := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [eotvos, abs_div, abs_mul, abs_of_pos h, abs_two, div_le_iff₀ h]
    linarith

/-- The Eötvös ratio of two bodies. The field strength drops out. -/
theorem eotvos_acceleration {g : ℝ} (hg : g ≠ 0) (δ s₁ s₂ : ℝ) :
    eotvos (acceleration g δ s₁) (acceleration g δ s₂) =
      2 * δ * (s₂ - s₁) / (2 - δ * (s₁ + s₂)) := by
  unfold eotvos acceleration
  rw [show 2 * (g * (1 - δ * s₁) - g * (1 - δ * s₂)) = g * (2 * δ * (s₂ - s₁)) by ring,
    show g * (1 - δ * s₁) + g * (1 - δ * s₂) = g * (2 - δ * (s₁ + s₂)) by ring,
    mul_div_mul_left _ _ hg]

/-- If fermions do not respond to the field, a body of bosons and a body of fermions have
ratio `2`. -/
theorem eotvos_of_no_fermion_response {g : ℝ} (hg : g ≠ 0) :
    eotvos (acceleration g 1 0) (acceleration g 1 1) = 2 := by
  rw [eotvos_acceleration hg]; norm_num

/-- The Eötvös ratio is at least `δ |s₁ - s₂|` in size. -/
theorem le_abs_eotvos {g δ s₁ s₂ : ℝ} (hg : g ≠ 0) (hδ : 0 ≤ δ) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (h : δ * (s₁ + s₂) < 2) :
    δ * |s₁ - s₂| ≤ |eotvos (acceleration g δ s₁) (acceleration g δ s₂)| := by
  have hp : 0 < 2 - δ * (s₁ + s₂) := by linarith
  have hn : 0 ≤ δ * |s₁ - s₂| := by positivity
  have hm : 0 ≤ δ * (s₁ + s₂) := by positivity
  rw [eotvos_acceleration hg, abs_div, abs_of_pos hp, le_div_iff₀ hp, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * δ), abs_sub_comm s₂ s₁]
  nlinarith [mul_nonneg hn hm]

/-- If fermions do not respond to the field, bodies whose fractions differ by `1e-3` have a ratio
of at least `1e-3`. -/
theorem le_abs_eotvos_one {g s₁ s₂ : ℝ} (hg : g ≠ 0) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (h : s₁ + s₂ < 2) (hs : 1e-3 ≤ |s₁ - s₂|) :
    1e-3 ≤ |eotvos (acceleration g 1 s₁) (acceleration g 1 s₂)| := by
  have := le_abs_eotvos hg zero_le_one hs₁ hs₂ (by linarith)
  linarith

/-- A limit on the Eötvös ratio limits the share of the field that acts on bosons only. -/
theorem share_le {g δ s₁ s₂ ε : ℝ} (hg : g ≠ 0) (hδ : 0 ≤ δ) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (h : δ * (s₁ + s₂) < 2) (hs : s₁ ≠ s₂)
    (hε : |eotvos (acceleration g δ s₁) (acceleration g δ s₂)| ≤ ε) : δ ≤ ε / |s₁ - s₂| := by
  rw [le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hs))]
  exact (le_abs_eotvos hg hδ hs₁ hs₂ h).trans hε

/-- The limit for a ratio of at most `1e-14` and fractions assumed to differ by at least
`1e-3`. -/
theorem share_le_microscope {g δ s₁ s₂ : ℝ} (hg : g ≠ 0) (hδ : 0 ≤ δ) (hs₁ : 0 ≤ s₁)
    (hs₂ : 0 ≤ s₂) (h : δ * (s₁ + s₂) < 2) (hs : 1e-3 ≤ |s₁ - s₂|)
    (hε : |eotvos (acceleration g δ s₁) (acceleration g δ s₂)| ≤ 1e-14) : δ ≤ 1e-11 := by
  have h1 := (le_abs_eotvos hg hδ hs₁ hs₂ h).trans hε
  have h2 : δ * 1e-3 ≤ δ * |s₁ - s₂| := by gcongr
  linarith

/-- The two bodies fall alike exactly if `δ = 0` or their fractions agree. -/
theorem eotvos_eq_zero_iff {g δ s₁ s₂ : ℝ} (hg : g ≠ 0) (h : δ * (s₁ + s₂) < 2) :
    eotvos (acceleration g δ s₁) (acceleration g δ s₂) = 0 ↔ δ = 0 ∨ s₁ = s₂ := by
  have hp : 2 - δ * (s₁ + s₂) ≠ 0 := by linarith
  rw [eotvos_acceleration hg, div_eq_zero_iff, or_iff_left hp, mul_eq_zero, mul_eq_zero,
    or_iff_right two_ne_zero, sub_eq_zero, eq_comm (a := s₂)]

/-- For every limit above zero some `δ > 0` stays below it, for all pairs of bodies. -/
theorem exists_share_below {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g s₁ s₂ : ℝ, g ≠ 0 → 0 ≤ s₁ → s₁ ≤ 1 → 0 ≤ s₂ → s₂ ≤ 1 →
      |eotvos (acceleration g δ s₁) (acceleration g δ s₂)| < ε := by
  refine ⟨min (1 / 2) (ε / 4), by positivity, fun g s₁ s₂ hg h₁ h₁' h₂ h₂' => ?_⟩
  set δ := min (1 / 2) (ε / 4) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε / 4 := min_le_right _ _
  have hs : δ * (s₁ + s₂) ≤ 1 / 2 * 2 := by gcongr; linarith
  have hp : 0 < 2 - δ * (s₁ + s₂) := by linarith
  have hd : |s₂ - s₁| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [eotvos_acceleration hg, abs_div, abs_of_pos hp, div_lt_iff₀ hp, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * δ)]
  have h1 : 2 * δ * |s₂ - s₁| ≤ 2 * δ * 1 := by gcongr
  nlinarith

end SKEFTHawking.VestigialFreeFall
