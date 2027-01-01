import SKEFTHawking.VestigialEOS
import SKEFTHawking.DESIComparison
import Mathlib

/-!
# Thermodynamics of a condensate from its Helmholtz free energy

For a Helmholtz free energy per volume `f(T)` at zero chemical potential, the entropy density is
`s = -f'`, the pressure is `p = -f`, and the energy density is `ρ = f + T s = f - T f'`. This
module takes these as the definitions, checks the first law `dρ = T ds`, and applies them to the
condensate free energy `VestigialEOS.f_vest`, `f(τ) = -f₀ (1 - τ²)²` with `τ = T / T_c`.

* The energy density is `ρ = -f₀ (1 - τ²)(1 + 3τ²)`. The function `VestigialEOS.rho_vest` is
  `f + τ f'`, which has the opposite sign in front of the entropy term
  (`rho_vest_eq_add_mul_deriv`). The two agree on `[0, 1]` only at the end points.
* The ratio `p / ρ` is `-(1 - τ²)/(1 + 3τ²)`. It has no pole and lies strictly between `-1` and
  `0` for `0 < τ < 1`.
* For a free energy that is nondecreasing and nonpositive up to `T_c`, both `ρ` and `ρ + p` are
  nonpositive. With a constant `Λ` added and a positive total energy density, `p / ρ ≤ -1`.

## Scope

These are statements about the condensate term alone. The entropy of the normal state is left
out. A complete equilibrium system at zero chemical potential has `ρ + p = T s ≥ 0`, so the
signs below do not describe a complete equilibrium fluid. No statement about perturbations or
stability is made.
-/

namespace SKEFTHawking.CondensateThermodynamics

open SKEFTHawking.VestigialEOS SKEFTHawking.DESIComparison
open Filter Topology

/-! ## Densities of a general free energy -/

/-- Entropy density `s = -df/dT` of a Helmholtz free energy per volume `f`. -/
noncomputable def entropyDensity (f : ℝ → ℝ) (T : ℝ) : ℝ := -deriv f T

/-- Pressure `p = -f` at zero chemical potential. -/
def pressure (f : ℝ → ℝ) (T : ℝ) : ℝ := -f T

/-- Energy density `ρ = f + T s`, the Legendre transform of the Helmholtz free energy. -/
noncomputable def energyDensity (f : ℝ → ℝ) (T : ℝ) : ℝ := f T + T * entropyDensity f T

/-- Equation-of-state ratio `w = p / ρ`. In Lean this is `0` where `ρ = 0`. -/
noncomputable def eqOfState (f : ℝ → ℝ) (T : ℝ) : ℝ := pressure f T / energyDensity f T

/-- The energy density written with the derivative of the free energy: `ρ = f - T f'`. -/
theorem energyDensity_eq_sub (f : ℝ → ℝ) (T : ℝ) :
    energyDensity f T = f T - T * deriv f T := by
  unfold energyDensity entropyDensity; ring

/-- Euler relation at zero chemical potential: `ρ + p = T s`. This holds by the definitions of
`ρ` and `p`; the check on the definition of `ρ` is `energyDensity_first_law`, which fixes it up to a
constant. -/
theorem energyDensity_add_pressure (f : ℝ → ℝ) (T : ℝ) :
    energyDensity f T + pressure f T = T * entropyDensity f T := by
  unfold energyDensity pressure; ring

/-- First law at fixed volume, `dρ = T ds`: if `f` is twice differentiable at `T`, then
`ρ'(T) = T s'(T)`. -/
theorem energyDensity_first_law {f : ℝ → ℝ} {T : ℝ} (hf : DifferentiableAt ℝ f T)
    (hf' : DifferentiableAt ℝ (deriv f) T) :
    HasDerivAt (energyDensity f) (T * deriv (entropyDensity f) T) T := by
  have hs : HasDerivAt (entropyDensity f) (deriv (entropyDensity f) T) T :=
    DifferentiableAt.hasDerivAt (f := entropyDensity f) hf'.neg
  have h := hf.hasDerivAt.add ((hasDerivAt_id T).mul hs)
  refine h.congr_deriv ?_
  simp only [id, entropyDensity]; ring

/-- Scaling to the reduced temperature `τ = T / T_c` at fixed `T_c`: the entropy density of
`T ↦ g (T / T_c)` is that of `g` divided by `T_c`. -/
theorem entropyDensity_scale (g : ℝ → ℝ) (Tc T : ℝ) :
    entropyDensity (fun T => g (T / Tc)) T = entropyDensity g (T / Tc) / Tc := by
  have h : deriv (fun T => g (T / Tc)) T = Tc⁻¹ * deriv g (T / Tc) := by
    simpa [div_eq_inv_mul] using deriv_comp_mul_left Tc⁻¹ g T
  unfold entropyDensity
  rw [h]; ring

/-- Scaling to the reduced temperature `τ = T / T_c` at fixed `T_c`: the energy density of
`T ↦ g (T / T_c)` at `T` is `g - τ g'` at `τ = T / T_c`, with no factor of `T_c`. -/
theorem energyDensity_scale (g : ℝ → ℝ) (Tc T : ℝ) :
    energyDensity (fun T => g (T / Tc)) T = energyDensity g (T / Tc) := by
  unfold energyDensity
  rw [entropyDensity_scale]; ring

/-! ## The condensate free energy `f_vest` -/

/-- Derivative of the condensate free energy in the reduced temperature:
`f' = 4 f₀ τ (1 - τ²)`. It is positive for `0 < τ < 1`, so the condensate term lowers the
entropy. -/
theorem hasDerivAt_f_vest (V : VestigialParams) (τ : ℝ) :
    HasDerivAt (f_vest V) (4 * V.f_0 * τ * (1 - τ ^ 2)) τ := by
  have h := (((hasDerivAt_pow 2 τ).const_sub 1).pow 2).const_mul (-V.f_0)
  refine h.congr_deriv ?_
  norm_num; ring

/-- The derivative of `f_vest` as a function. -/
theorem deriv_f_vest (V : VestigialParams) :
    deriv (f_vest V) = fun τ => 4 * V.f_0 * τ * (1 - τ ^ 2) :=
  funext fun τ => (hasDerivAt_f_vest V τ).deriv

/-- Energy density of the condensate free energy: `ρ = -f₀ (1 - τ²)(1 + 3τ²)`. -/
theorem energyDensity_f_vest (V : VestigialParams) (τ : ℝ) :
    energyDensity (f_vest V) τ = -V.f_0 * (1 - τ ^ 2) * (1 + 3 * τ ^ 2) := by
  rw [energyDensity_eq_sub, deriv_f_vest]
  simp only [f_vest]; ring

/-- The energy density of the condensate term is negative for `0 ≤ τ < 1`: it has no range of
positive energy. -/
theorem energyDensity_f_vest_neg (V : VestigialParams) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) :
    energyDensity (f_vest V) τ < 0 := by
  have hx : 0 < 1 - τ ^ 2 := by nlinarith
  have h := mul_pos (mul_pos V.f_0_pos hx) (by positivity : 0 < 1 + 3 * τ ^ 2)
  rw [energyDensity_f_vest]
  linarith

/-- The same energy density in the physical temperature, for the free energy
`T ↦ f_vest (T / T_c)` differentiated with respect to `T` at fixed `T_c`. -/
theorem energyDensity_f_vest_temperature (V : VestigialParams) (T : ℝ) :
    energyDensity (fun T => f_vest V (T / V.T_c)) T =
      -V.f_0 * (1 - (T / V.T_c) ^ 2) * (1 + 3 * (T / V.T_c) ^ 2) := by
  rw [energyDensity_scale, energyDensity_f_vest]

/-- The function `VestigialEOS.rho_vest` is `f + τ f'`. The energy density of the Helmholtz free
energy `f` is `f - τ f'` (`energyDensity_eq_sub`). -/
theorem rho_vest_eq_add_mul_deriv (V : VestigialParams) (τ : ℝ) :
    rho_vest V τ = f_vest V τ + τ * deriv (f_vest V) τ := by
  rw [deriv_f_vest]
  simp only [rho_vest, f_vest]; ring

/-- The gap between `rho_vest` and the energy density is `2 τ f' = 8 f₀ τ² (1 - τ²)`. -/
theorem rho_vest_sub_energyDensity (V : VestigialParams) (τ : ℝ) :
    rho_vest V τ - energyDensity (f_vest V) τ = 8 * V.f_0 * τ ^ 2 * (1 - τ ^ 2) := by
  rw [energyDensity_f_vest]
  simp only [rho_vest]; ring

/-- For every `0 < τ < 1` the energy density lies strictly below `rho_vest`. -/
theorem energyDensity_lt_rho_vest (V : VestigialParams) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    energyDensity (f_vest V) τ < rho_vest V τ := by
  have hτ : 0 < 1 - τ ^ 2 := by nlinarith
  have hpos : 0 < 8 * V.f_0 * τ ^ 2 * (1 - τ ^ 2) := by
    have := V.f_0_pos
    positivity
  linarith [rho_vest_sub_energyDensity V τ]

/-- On `[0, 1]`, `rho_vest` equals the energy density only at `τ = 0` and `τ = 1`. -/
theorem rho_vest_eq_energyDensity_iff (V : VestigialParams) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    rho_vest V τ = energyDensity (f_vest V) τ ↔ τ = 0 ∨ τ = 1 := by
  constructor
  · intro h
    rcases h0.eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    rcases h1.eq_or_lt with h1 | h1
    · exact Or.inr h1
    exact absurd h (energyDensity_lt_rho_vest V h0 h1).ne'
  · intro h
    have hd := rho_vest_sub_energyDensity V τ
    rcases h with rfl | rfl <;> norm_num at hd <;> linarith

/-- At `τ² = 1/5`, where `rho_vest` vanishes, the energy density is `-(32/25) f₀`. -/
theorem energyDensity_f_vest_at_fifth (V : VestigialParams) {τ : ℝ} (hτ : τ ^ 2 = 1 / 5) :
    rho_vest V τ = 0 ∧ energyDensity (f_vest V) τ = -(32 / 25) * V.f_0 := by
  rw [energyDensity_f_vest]
  simp only [rho_vest, hτ]
  constructor <;> ring

/-! ## The ratio `p / ρ` of the condensate term -/

/-- Equation-of-state ratio of the condensate term: `w = -(1 - τ²)/(1 + 3τ²)`. At `τ² = 1` both
`p` and `ρ` vanish, so that point is excluded. -/
theorem eqOfState_f_vest (V : VestigialParams) {τ : ℝ} (hτ : τ ^ 2 ≠ 1) :
    eqOfState (f_vest V) τ = -(1 - τ ^ 2) / (1 + 3 * τ ^ 2) := by
  have h1 : 1 - τ ^ 2 ≠ 0 := sub_ne_zero.mpr hτ.symm
  have h2 : 1 + 3 * τ ^ 2 ≠ 0 := by positivity
  have h3 := V.f_0_pos.ne'
  rw [eqOfState, energyDensity_f_vest, div_eq_div_iff (by simp [h1, h2, h3]) h2]
  simp only [pressure, f_vest]; ring

/-- For `0 < τ < 1` the ratio lies strictly between `-1` and `0`. There is no pole and no range
with `w < -1`. The energy density is negative there, so this is not a statement about
acceleration. -/
theorem eqOfState_f_vest_mem_Ioo (V : VestigialParams) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    eqOfState (f_vest V) τ ∈ Set.Ioo (-1 : ℝ) 0 := by
  have hx : τ ^ 2 < 1 := by nlinarith
  have hx0 : 0 < τ ^ 2 := by positivity
  rw [eqOfState_f_vest V hx.ne]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Below `T_c`, the ratio takes the value `-73/100` exactly at `τ² = 27/319`. -/
theorem eqOfState_f_vest_eq_iff (V : VestigialParams) {τ : ℝ} (hτ : τ ^ 2 < 1) :
    eqOfState (f_vest V) τ = -73 / 100 ↔ τ ^ 2 = 27 / 319 := by
  rw [eqOfState_f_vest V hτ.ne, div_eq_div_iff (by positivity) (by norm_num)]
  constructor <;> intro h <;> linarith

/-! ## A general condensate, with and without a constant -/

/-- A nondecreasing free energy on `[0, T_c]` has `T f' ≥ 0` there. -/
theorem mul_deriv_nonneg_of_monotoneOn {f : ℝ → ℝ} {Tc T : ℝ}
    (hmono : MonotoneOn f (Set.Icc 0 Tc)) (hT : T ∈ Set.Icc 0 Tc)
    (hd : DifferentiableAt ℝ f T) : 0 ≤ T * deriv f T := by
  rcases hT.1.eq_or_lt with h | h
  · simp [← h]
  have hu : UniqueDiffWithinAt ℝ (Set.Icc 0 Tc) T :=
    uniqueDiffOn_Icc (h.trans_le hT.2) T hT
  rw [← hd.derivWithin hu]
  exact mul_nonneg h.le hmono.derivWithin_nonneg

/-- Condensate term of a general free energy: if `f` is nondecreasing on `[0, T_c]` and
`f(T_c) ≤ 0` (so `f ≤ 0` on the interval), then `ρ ≤ 0` and `ρ + p ≤ 0` at every temperature of
`[0, T_c]` where `f` is differentiable. This concerns the condensate term alone. The entropy of
the normal state is left out, and a complete equilibrium system has `ρ + p = T s ≥ 0`. -/
theorem energyDensity_nonpos_of_monotoneOn {f : ℝ → ℝ} {Tc T : ℝ}
    (hmono : MonotoneOn f (Set.Icc 0 Tc)) (hTc : f Tc ≤ 0) (hT : T ∈ Set.Icc 0 Tc)
    (hd : DifferentiableAt ℝ f T) :
    energyDensity f T ≤ 0 ∧ energyDensity f T + pressure f T ≤ 0 := by
  have h1 := mul_deriv_nonneg_of_monotoneOn hmono hT hd
  have h2 : f T ≤ f Tc := hmono hT ⟨hT.1.trans hT.2, le_rfl⟩ hT.2
  rw [energyDensity_eq_sub, pressure]
  constructor <;> linarith

/-- Adding a constant `Λ` to the free energy adds `Λ` to the energy density. -/
theorem energyDensity_add_const (f : ℝ → ℝ) (Λ T : ℝ) :
    energyDensity (fun T => f T + Λ) T = energyDensity f T + Λ := by
  rw [energyDensity_eq_sub, energyDensity_eq_sub, deriv_add_const]; ring

/-- With a constant `Λ` added, `p = -f - Λ` and `ρ_tot = ρ + Λ`, the ratio satisfies
`w_tot + 1 = -T f' / ρ_tot` wherever `ρ_tot ≠ 0`. -/
theorem eqOfState_add_const_add_one {f : ℝ → ℝ} {Λ T : ℝ} (hρ : energyDensity f T + Λ ≠ 0) :
    eqOfState (fun T => f T + Λ) T + 1 = -(T * deriv f T) / (energyDensity f T + Λ) := by
  rw [eqOfState, energyDensity_add_const, div_add_one hρ]
  congr 1
  rw [energyDensity_eq_sub, pressure]; ring

/-- A condensate plus a constant, with positive total energy density, has `w_tot ≤ -1` on
`[0, T_c]`. This concerns the condensate term and the constant alone. The entropy of the normal
state is left out, and a complete equilibrium system has `ρ + p = T s ≥ 0`. -/
theorem eqOfState_add_const_le_neg_one {f : ℝ → ℝ} {Λ Tc T : ℝ}
    (hmono : MonotoneOn f (Set.Icc 0 Tc)) (hT : T ∈ Set.Icc 0 Tc)
    (hd : DifferentiableAt ℝ f T) (hρ : 0 < energyDensity f T + Λ) :
    eqOfState (fun T => f T + Λ) T ≤ -1 := by
  have h := eqOfState_add_const_add_one hρ.ne'
  have h2 : -(T * deriv f T) / (energyDensity f T + Λ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_deriv_nonneg_of_monotoneOn hmono hT hd)) hρ.le
  linarith

/-- The inequality is strict where `T > 0` and `f' > 0`: then `w_tot < -1`. -/
theorem eqOfState_add_const_lt_neg_one {f : ℝ → ℝ} {Λ T : ℝ} (hT : 0 < T)
    (hf : 0 < deriv f T) (hρ : 0 < energyDensity f T + Λ) :
    eqOfState (fun T => f T + Λ) T < -1 := by
  have h := eqOfState_add_const_add_one hρ.ne'
  have h2 : -(T * deriv f T) / (energyDensity f T + Λ) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hT hf)) hρ
  linarith

/-- The condensate free energy `f_vest` plus any constant `Λ` with positive total energy density
has `w_tot < -1` for every `0 < τ < 1`. This concerns the condensate term and the constant alone,
without the entropy of the normal state. -/
theorem eqOfState_f_vest_add_const_lt_neg_one (V : VestigialParams) {Λ τ : ℝ} (h0 : 0 < τ)
    (h1 : τ < 1) (hρ : 0 < energyDensity (f_vest V) τ + Λ) :
    eqOfState (fun τ => f_vest V τ + Λ) τ < -1 := by
  refine eqOfState_add_const_lt_neg_one h0 ?_ hρ
  have hτ : 0 < 1 - τ ^ 2 := by nlinarith
  have := V.f_0_pos
  rw [deriv_f_vest]
  positivity

/-- A candidate whose present value `w₀` is that of `f_vest` plus a constant `Λ`, with positive
total energy density, lies in neither the 1σ nor the 3σ region of `DESIComparison`, whatever its
`w_a`: those regions need `w₀ ≥ -0.8` and `w₀ ≥ -0.95`. -/
theorem f_vest_add_const_not_in_desi_region (V : VestigialParams) {Λ τ : ℝ} (wa : ℝ)
    (h0 : 0 < τ) (h1 : τ < 1) (hρ : 0 < energyDensity (f_vest V) τ + Λ) :
    ¬ InDESIRegion ⟨eqOfState (fun τ => f_vest V τ + Λ) τ, wa⟩ desiDR2_1sigma ∧
      ¬ InDESIRegion ⟨eqOfState (fun τ => f_vest V τ + Λ) τ, wa⟩ desiDR2_3sigma := by
  have h := eqOfState_f_vest_add_const_lt_neg_one V h0 h1 hρ
  constructor <;> intro hR <;> have hw := hR.1 <;>
    norm_num [desiDR2_1sigma, desiDR2_3sigma] at hw <;> linarith

/-! ## The slope `dp/dρ` along the branch -/

/-- Derivative of the pressure of `f_vest`: `p' = -4 f₀ τ (1 - τ²)`. -/
theorem hasDerivAt_pressure_f_vest (V : VestigialParams) (τ : ℝ) :
    HasDerivAt (pressure (f_vest V)) (-(4 * V.f_0 * τ * (1 - τ ^ 2))) τ :=
  (hasDerivAt_f_vest V τ).neg

/-- Derivative of the energy density of `f_vest`: `ρ' = -4 f₀ τ (1 - 3τ²)`. -/
theorem hasDerivAt_energyDensity_f_vest (V : VestigialParams) (τ : ℝ) :
    HasDerivAt (energyDensity (f_vest V)) (-(4 * V.f_0 * τ * (1 - 3 * τ ^ 2))) τ := by
  have hfun : energyDensity (f_vest V) =
      fun τ => -V.f_0 * (1 + 2 * τ ^ 2 - 3 * τ ^ 4) := by
    funext τ
    rw [energyDensity_f_vest]; ring
  rw [hfun]
  have h := ((((hasDerivAt_pow 2 τ).const_mul 2).const_add 1).sub
    ((hasDerivAt_pow 4 τ).const_mul 3)).const_mul (-V.f_0)
  refine h.congr_deriv ?_
  norm_num; ring

/-- Slope of pressure against energy density along the branch, as a ratio of derivatives in `τ`:
`dp/dρ = (1 - τ²)/(1 - 3τ²)` for `τ ≠ 0` and `τ² ≠ 1/3`. This is the slope of an equation of
state from which the normal state has been left out. It is not a signal speed, and no stability
statement follows from its sign or size. -/
theorem slope_f_vest (V : VestigialParams) {τ : ℝ} (h0 : τ ≠ 0) (h3 : τ ^ 2 ≠ 1 / 3) :
    deriv (pressure (f_vest V)) τ / deriv (energyDensity (f_vest V)) τ =
      (1 - τ ^ 2) / (1 - 3 * τ ^ 2) := by
  have h3' : 1 - 3 * τ ^ 2 ≠ 0 := fun h => h3 (by linarith)
  have hc : -(4 * V.f_0 * τ) ≠ 0 := by simp [V.f_0_pos.ne', h0]
  rw [(hasDerivAt_pressure_f_vest V τ).deriv, (hasDerivAt_energyDensity_f_vest V τ).deriv,
    ← neg_mul (4 * V.f_0 * τ), ← neg_mul (4 * V.f_0 * τ), mul_div_mul_left _ _ hc]

/-- The slope `dp/dρ` of the condensate term tends to `1` as `τ → 0`. The function
`VestigialEOS.cs_sq_vest`, built from `rho_vest`, has the value `-1/3` at `0` instead. This limit
is not a signal speed, and no stability statement follows. -/
theorem tendsto_slope_f_vest (V : VestigialParams) :
    Tendsto (fun τ => deriv (pressure (f_vest V)) τ / deriv (energyDensity (f_vest V)) τ)
      (𝓝[≠] 0) (𝓝 1) := by
  have hn : Continuous fun τ : ℝ => 1 - τ ^ 2 := by fun_prop
  have hd : Continuous fun τ : ℝ => 1 - 3 * τ ^ 2 := by fun_prop
  have hq : Continuous fun τ : ℝ => τ ^ 2 := by fun_prop
  have hc : ContinuousAt (fun τ : ℝ => (1 - τ ^ 2) / (1 - 3 * τ ^ 2)) 0 :=
    hn.continuousAt.div hd.continuousAt (by norm_num)
  have hlim : Tendsto (fun τ : ℝ => (1 - τ ^ 2) / (1 - 3 * τ ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using this
  refine hlim.congr' ?_
  have hsq : ∀ᶠ τ : ℝ in 𝓝 0, τ ^ 2 ≠ 1 / 3 :=
    hq.continuousAt.eventually_ne (by norm_num)
  filter_upwards [self_mem_nhdsWithin, hsq.filter_mono nhdsWithin_le_nhds] with τ h0 h3
  exact (slope_f_vest V h0 h3).symm

/-! ## The CPL slope of the condensate term without a constant -/

/-- Derivative of `w = p / ρ` along the scale factor at `a = 1`, for a reduced temperature with
`dτ²/da = -3 Ω_m τ²` at `a = 1`. That rule is an input taken from the source of `VestigialEOS`; it
is not derived here. The CPL parameter `w_a = -dw/da` is therefore
`12 Ω_m τ₀²/(1 + 3τ₀²)²`, with the opposite sign to `VestigialEOS.cpl_wa`. -/
theorem hasDerivAt_eqOfState_f_vest_scaleFactor (V : VestigialParams) {τ : ℝ → ℝ} {Ωm : ℝ}
    (hτ : HasDerivAt (fun a => τ a ^ 2) (-3 * Ωm * τ 1 ^ 2) 1) (h1 : τ 1 ^ 2 < 1) :
    HasDerivAt (fun a => eqOfState (f_vest V) (τ a))
      (-(12 * Ωm * τ 1 ^ 2 / (1 + 3 * τ 1 ^ 2) ^ 2)) 1 := by
  have hd : 1 + 3 * τ 1 ^ 2 ≠ 0 := by positivity
  have h := ((hτ.const_sub 1).neg).div ((hτ.const_mul 3).const_add 1) hd
  have hev : ∀ᶠ a in 𝓝 (1 : ℝ), τ a ^ 2 ≠ 1 := hτ.continuousAt.eventually_ne h1.ne
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hev] with a ha
    simpa using eqOfState_f_vest V ha
  · simp only [Pi.neg_apply]
    field_simp
    ring

/-- The condensate term without a constant does reach `w₀ = -0.73`, with negative energy
density. Under the rule `dτ²/da = -3 Ω_m τ²`, which leaves out the contribution of the
condensate to the expansion, with `Ω_m ≥ 0` its `w_a = -dw/da` is nonnegative, so the pair `(w₀, w_a)`
lies in neither the 1σ nor the 3σ region of `DESIComparison`, which need `w_a ≤ -0.75` and
`w_a ≤ -0.20`. -/
theorem f_vest_not_in_desi_region (V : VestigialParams) {τ : ℝ → ℝ} {Ωm : ℝ} (hΩ : 0 ≤ Ωm)
    (hτ : HasDerivAt (fun a => τ a ^ 2) (-3 * Ωm * τ 1 ^ 2) 1) (h1 : τ 1 ^ 2 < 1) :
    ¬ InDESIRegion ⟨eqOfState (f_vest V) (τ 1),
        -deriv (fun a => eqOfState (f_vest V) (τ a)) 1⟩ desiDR2_1sigma ∧
      ¬ InDESIRegion ⟨eqOfState (f_vest V) (τ 1),
        -deriv (fun a => eqOfState (f_vest V) (τ a)) 1⟩ desiDR2_3sigma := by
  have hwa : 0 ≤ 12 * Ωm * τ 1 ^ 2 / (1 + 3 * τ 1 ^ 2) ^ 2 := by positivity
  rw [(hasDerivAt_eqOfState_f_vest_scaleFactor V hτ h1).deriv, neg_neg]
  constructor <;> intro hR <;> have hw := hR.2.2.2 <;>
    norm_num [desiDR2_1sigma, desiDR2_3sigma] at hw <;> linarith

end SKEFTHawking.CondensateThermodynamics
