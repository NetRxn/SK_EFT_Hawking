import SKEFTHawking.CosmologicalConstant
import SKEFTHawking.DeSitterVacuumScale
import SKEFTHawking.FLRWDynamics

/-!
# The de Sitter temperature and the horizon entropy

Suppose the vacuum of a flat universe with constant expansion rate `H` has a local temperature
`T = c·H`. The Friedmann equation then makes its energy density quadratic in `T`, and the first
law `dρ = T ds` with `s(0) = 0` fixes the entropy density. This file compares the entropy in one
Hubble volume with the horizon entropy `A/(4G)`.

## Main results

* `entropyDensity_unique`: the first law and `s(0) = 0` determine the entropy density, and
  `entropyDensity_first_law` shows that it satisfies the first law.
* `hubble_entropy_eq`: the entropy in a Hubble volume is `1/(π·c)` times the horizon entropy.
* `hubble_entropy_eq_horizon_iff`: the two are equal exactly when the temperature is `H/π`.
* `hubble_entropy_gibbons_hawking`: the temperature `H/(2π)` gives twice the horizon entropy.
* `temperature_mul_entropy`: `T·s = 2ρ`. With the vacuum pressure `−ρ` the usual relation
  `T·s = ρ + p` fails, and a gravitational term has to be added.

The equality at `T = H/π` is Eq. (27) of Volovik, arXiv:2312.02292v16.

## Scope

The relation holds for every expansion rate, so it does not predict a density.
-/

noncomputable section
open Real

namespace SKEFTHawking.DeSitterHorizonEntropy

/-- The density `3H²/(8πG)` of a flat universe, in terms of the temperature `T = c·H`. -/
def density (G c T : ℝ) : ℝ := 3 / (8 * π * G) * (T / c) ^ 2

/-- At `T = H/π` this is the density of `DeSitterVacuumScale`. -/
theorem density_one_div_pi (G T : ℝ) :
    density G (1 / π) T = DeSitterVacuumScale.vacuumDensity G T := by
  have := pi_pos
  unfold density DeSitterVacuumScale.vacuumDensity
  field_simp

/-- The entropy density `3T/(4πGc²)`. -/
def entropyDensity (G c T : ℝ) : ℝ := 3 * T / (4 * π * G * c ^ 2)

/-- The volume of a ball with the Hubble radius `1/H`. -/
def hubbleVolume (H : ℝ) : ℝ := 4 / 3 * π * (1 / H) ^ 3

/-- The entropy `A/(4G)` of a horizon with radius `1/H`. -/
def horizonEntropy (G H : ℝ) : ℝ := 4 * π * (1 / H) ^ 2 / (4 * G)

/-- The density is the one the flat Friedmann equation assigns to the rate `H`. -/
theorem density_eq_iff {G c H : ℝ} (hG : 0 < G) (hc : c ≠ 0) (ρ a : ℝ) :
    FLRWDynamics.hubbleSquared G ρ 0 a = H ^ 2 ↔ ρ = density G c (c * H) := by
  have := pi_pos
  rw [FLRWDynamics.hubbleSquared_flat, density, mul_div_cancel_left₀ _ hc]
  field_simp

theorem hasDerivAt_density (G c T : ℝ) :
    HasDerivAt (density G c) (T * (3 / (4 * π * G * c ^ 2))) T := by
  refine ((((hasDerivAt_id' T).div_const c).pow 2).const_mul (3 / (8 * π * G))).congr_deriv ?_
  push_cast; ring

/-- The entropy density satisfies the first law `dρ = T ds`. -/
theorem entropyDensity_first_law (G c T : ℝ) :
    ∃ s', HasDerivAt (entropyDensity G c) s' T ∧ HasDerivAt (density G c) (T * s') T := by
  refine ⟨_, ?_, hasDerivAt_density G c T⟩
  refine (((hasDerivAt_id' T).const_mul 3).div_const (4 * π * G * c ^ 2)).congr_deriv ?_
  ring

/-- **The first law and `s(0) = 0` determine the entropy density.** -/
theorem entropyDensity_unique {G c : ℝ} {s : ℝ → ℝ} (hcont : ContinuousOn s (Set.Ici 0))
    (h0 : s 0 = 0)
    (hs : ∀ T, 0 < T → ∃ s', HasDerivAt s s' T ∧ HasDerivAt (density G c) (T * s') T)
    {T : ℝ} (hT : 0 ≤ T) : s T = entropyDensity G c T := by
  rcases hT.eq_or_lt with rfl | hT
  · simp [h0, entropyDensity]
  obtain ⟨x, hx, h⟩ := exists_hasDerivAt_eq_slope s (fun _ => 3 / (4 * π * G * c ^ 2)) hT
    (hcont.mono fun x hx => hx.1) fun x hx => by
      obtain ⟨s', h1, h2⟩ := hs x hx.1
      rwa [← mul_left_cancel₀ hx.1.ne' (h2.unique (hasDerivAt_density G c x))]
  rw [h0, sub_zero, sub_zero, eq_div_iff hT.ne'] at h
  rw [← h, entropyDensity]; ring

/-- The entropy in a Hubble volume, for a temperature `c·H`. -/
theorem hubble_entropy_eq {G c H : ℝ} (hG : 0 < G) (hc : 0 < c) (hH : 0 < H) :
    entropyDensity G c (c * H) * hubbleVolume H = 1 / (π * c) * horizonEntropy G H := by
  have := pi_pos
  unfold entropyDensity hubbleVolume horizonEntropy
  field_simp

/-- **`H/π` is the only multiple of `H` for which the Hubble volume carries the horizon
    entropy.** -/
theorem hubble_entropy_eq_horizon_iff {G c H : ℝ} (hG : 0 < G) (hc : 0 < c) (hH : 0 < H) :
    entropyDensity G c (c * H) * hubbleVolume H = horizonEntropy G H ↔
      c * H = de_sitter_temperature_volovik H := by
  have := pi_pos
  have hS : horizonEntropy G H ≠ 0 := by unfold horizonEntropy; positivity
  rw [hubble_entropy_eq hG hc hH, mul_eq_right₀ hS, de_sitter_temperature_volovik,
    div_eq_one_iff_eq (by positivity)]
  constructor
  · intro h; field_simp; linarith
  · intro h; field_simp at h; linarith

/-- The Gibbons-Hawking temperature gives twice the horizon entropy. -/
theorem hubble_entropy_gibbons_hawking {G H : ℝ} (hG : 0 < G) (hH : 0 < H) :
    entropyDensity G (1 / (2 * π)) (gibbons_hawking_temperature H) *
      hubbleVolume H = 2 * horizonEntropy G H := by
  have := pi_pos
  have e : gibbons_hawking_temperature H = 1 / (2 * π) * H := by
    unfold gibbons_hawking_temperature; ring
  rw [e, hubble_entropy_eq hG (by positivity) hH]
  field_simp

/-- `T·s` is twice the energy density. -/
theorem temperature_mul_entropy (G c T : ℝ) :
    T * entropyDensity G c T = 2 * density G c T := by
  unfold entropyDensity density; ring

end SKEFTHawking.DeSitterHorizonEntropy
