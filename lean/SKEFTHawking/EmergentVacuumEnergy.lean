import Mathlib

/-!
# Vacuum energy in superfluid ³He-A and in a dilute condensate

Two published calculations ask how the energy of the vacuum enters an effective gravity whose
microscopic theory is known.

- **³He-A** (arXiv:1108.5086, equation (3)), for changes of the transverse speed `c⊥` only. With
  `r = √(-g₀) / √(-g)`, where `g₀` is the metric in equilibrium, the vacuum energy density is
  `lam √(-g₀)` times `profile r`.
- **Dilute Bose–Einstein condensate** (arXiv:1103.4841, equations (22) and (24)). In units of the
  leading energy density `gρ₀²/2`, the energy density of the cosmological term has magnitude
  `√(ρ₀ a³)` times a factor set by the ratio `lam/(gρ₀)` of the couplings.

## Results

- `profile_eq_zero_iff`: the ³He-A vacuum energy vanishes in equilibrium and nowhere else.
- `profile_zero`: in the state without gravity, `r = 0`, it equals `lam √(-g₀)`, which is
  therefore the difference of the two vacuum energies.
- `deriv_profile_eq_zero_iff`: for `r > 0` its derivative, which gives the cosmological term,
  vanishes only in equilibrium. The state without gravity is a second, unstable, stationary point
  in `c⊥` (`hasDerivAt_profile_sq_zero`).
- `profile_near_one`: close to equilibrium it is quadratic in the deviation.
- `tendsto_dilute`, `no_lower_bound`: at a fixed ratio `lam/(gρ₀)` the cosmological term of the
  condensate can be made smaller than any given fraction of the leading energy density by lowering
  `ρ₀ a³`. The ratio itself contains the density, so this is a statement about a family of
  condensates and not about one that expands.
-/

namespace SKEFTHawking.EmergentVacuumEnergy

open Real Filter Topology

/-- Vacuum energy density of ³He-A at zero pressure, in units of `lam √(-g₀)`. -/
noncomputable def profile (r : ℝ) : ℝ := r * log r - r + 1

/-- In the state without gravity the vacuum energy density is `lam √(-g₀)`. -/
theorem profile_zero : profile 0 = 1 := by simp [profile]

/-- In equilibrium the vacuum energy density is zero. -/
theorem profile_one : profile 1 = 0 := by simp [profile]

/-- Away from equilibrium the vacuum energy density is positive. -/
theorem profile_pos {r : ℝ} (hr : 0 ≤ r) (h1 : r ≠ 1) : 0 < profile r := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [profile]
  have h := log_lt_sub_one_of_pos (inv_pos.mpr hr) (by simpa using h1)
  rw [log_inv] at h
  have h2 := mul_lt_mul_of_pos_left h hr
  rw [mul_sub, mul_inv_cancel₀ hr.ne'] at h2
  unfold profile
  linarith

/-- The vacuum energy density vanishes only in equilibrium. -/
theorem profile_eq_zero_iff {r : ℝ} (hr : 0 ≤ r) : profile r = 0 ↔ r = 1 :=
  ⟨fun h => by_contra fun h1 => (profile_pos hr h1).ne' h, fun h => h ▸ profile_one⟩

/-- Rate of change of the vacuum energy density with `r`, which is proportional to the transverse
inverse metric `g¹¹ = g²² = c⊥²`. The cosmological term of arXiv:1108.5086 is
`(2/√-g) ∂ρ/∂g^{μν}`. -/
theorem hasDerivAt_profile {r : ℝ} (hr : 0 < r) : HasDerivAt profile (log r) r := by
  have h := (((hasDerivAt_id' r).mul (hasDerivAt_log hr.ne')).sub (hasDerivAt_id' r)).add_const 1
  refine h.congr_deriv ?_
  field_simp
  ring

/-- For `r > 0` the cosmological term vanishes only in equilibrium. -/
theorem deriv_profile_eq_zero_iff {r : ℝ} (hr : 0 < r) : deriv profile r = 0 ↔ r = 1 := by
  rw [(hasDerivAt_profile hr).deriv]
  exact ⟨fun h => eq_one_of_pos_of_log_eq_zero hr h, fun h => by simp [h]⟩

/-- As a function of the transverse speed, with `r = x²`, the vacuum energy density is stationary
in the state without gravity. -/
theorem hasDerivAt_profile_sq_zero : HasDerivAt (fun x => profile (x ^ 2)) 0 0 := by
  have h1 : HasDerivAt (fun x : ℝ => x * (x * log x)) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have h : Tendsto (fun x : ℝ => x * log x) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have : x ≠ 0 := hx
    simp only [slope_def_field, zero_mul, sub_zero]
    field_simp
  have h2 := ((h1.const_mul 2).sub ((hasDerivAt_id' (0 : ℝ)).pow 2)).add_const 1
  refine (h2.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp only [profile, log_pow, Pi.sub_apply, Pi.pow_apply]
  push_cast
  ring

/-- Close to equilibrium the vacuum energy density is half the square of the deviation. -/
theorem profile_near_one :
    Tendsto (fun r => profile r / (r - 1) ^ 2) (𝓝[≠] 1) (𝓝 (1 / 2)) := by
  have hpos : ∀ᶠ r : ℝ in 𝓝[≠] 1, 0 < r :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds one_pos)
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := log) (g' := fun r => 2 * (r - 1))
    (hpos.mono fun r hr => hasDerivAt_profile hr)
    (Eventually.of_forall fun r => ?_) ?_ ?_ ?_ ?_
  · exact (((hasDerivAt_id' r).sub_const 1).pow 2).congr_deriv (by simp)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr hr)
  · have h := (hasDerivAt_profile one_pos).continuousAt.tendsto
    rw [profile_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have h : Tendsto (fun r : ℝ => (r - 1) ^ 2) (𝓝 1) (𝓝 ((1 - 1) ^ 2)) :=
      ((continuous_id.sub continuous_const).pow 2).tendsto 1
    simpa using h.mono_left nhdsWithin_le_nhds
  · have h := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_log one_ne_zero)).const_mul (1 / 2)
    rw [inv_one, mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have : r - 1 ≠ 0 := sub_ne_zero.mpr hr
    simp only [slope_def_field, log_one, sub_zero]
    field_simp

/-- Magnitude of the cosmological term of the condensate in units of the leading energy
density, for diluteness `n = ρ₀ a³` and a factor `c` set by the ratio of the couplings. -/
noncomputable def diluteTerm (c n : ℝ) : ℝ := c * √n

/-- At a fixed ratio of the couplings, the cosmological term goes to zero with the diluteness
`ρ₀ a³`. -/
theorem tendsto_dilute (c : ℝ) : Tendsto (diluteTerm c) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun n => c * √n) (𝓝 0) (𝓝 (c * √0)) :=
    (continuous_const.mul continuous_sqrt).tendsto 0
  rw [sqrt_zero, mul_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- At a fixed ratio of the couplings, no positive fraction of the leading energy density is a
lower bound for the cosmological term. -/
theorem no_lower_bound (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ > 0, ∀ n, 0 < n → n < n₀ → |diluteTerm c n| < ε := by
  have h0 : Tendsto (fun n => |diluteTerm c n|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_dilute c).abs
  have h := h0.eventually (gt_mem_nhds hε)
  obtain ⟨n₀, h0, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact ⟨n₀, h0, fun n hn hn' => h1 ⟨hn, hn'⟩⟩

end SKEFTHawking.EmergentVacuumEnergy
