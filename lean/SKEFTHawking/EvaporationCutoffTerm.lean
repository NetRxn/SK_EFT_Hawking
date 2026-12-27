import Mathlib

/-!
# The next cutoff term of the one-loop evaporation law

`EvaporationTurnoverNoGo` shows that cooling from the critical mass `M_c`
needs a term of relative order `1/(r_h Λ)⁴` far larger than the first-order
one. This module takes the value of that term from the one-loop determinant
and states what it implies.

## Inputs (not derived here)

* **The one-loop free energy.** For massless fields with a proper-time
  cutoff, `β F = I_cl + W`, with `W = ∓ ½ ∫ ds/s · w(s Λ²) · Tr e^{−sD}`
  (upper sign for a real scalar) and heat-kernel expansion
  `Tr e^{−sD} = (4πs)⁻² Σ_k s^k A_k`. On Euclidean Schwarzschild at inverse
  temperature `β`: the `A₁` term induces `G`, the `A₂` term gives the
  logarithm whose coefficient is Fursaev's `σ`, and the `A₃` term gives
  `C/β²`. Curvature-squared terms are inert. The mass is
  `M = ∂_β (β F)`, as in Fursaev (hep-th/9412161).
* **The coefficient `A₃`.** From the `a₆` formula of Gilkey as given in
  Vassilevich, Phys. Rept. 388, 279 (hep-th/0306138), Eq. (4.29), evaluated
  on Schwarzschild: `A₃ β² = 32π⁴/945` for a real scalar and `128π⁴/945` for
  a Dirac spinor. For a sharp cutoff this gives the reduced coefficients
  `γ = 1/1260` for pure scalar content and `γ = −1/630` for pure
  two-component fermion content; `γ` is an average over the species.
  The proper-time integral of the `A₃` term diverges at large `s`; the
  coefficient is its cutoff-dependent part.
* **Normalisation.** These values are for a sharp cutoff with
  `G Λ² = 12π / N`, that is `α = 1` in the convention of
  `EvaporationTurnoverNoGo`. In general `a` is linear in `α`, and `γ` is
  multiplied by `α · E[1/u]`, with `u` in units of `Λ²`. When `G` is wholly
  induced, `α = 1/E[u]` and this factor is `α² ρ` with
  `ρ = E[u] · E[1/u]`. The multiplier `ρ` in the theorems below stands for
  the whole factor; it equals the spread at `α = 1`.
* **The regulator.** For a weight `w` increasing from 0 to 1, `G` fixes the
  first moment and the `A₃` term carries the inverse moment, so at `α = 1`
  `γ` is multiplied by `ρ = E[u] · E[1/u] ≥ 1`, the mean taken over the measure
  `dw`. `spread_ge_one` proves the inequality for finitely many scales; the
  link between `ρ` and `γ` is an input. `ρ = 1` for a sharp cutoff. The sign of `γ` is the
  same for every such weight; its size is bounded only from below.

## The law and the meaning of a turnover

In the reduced variables `x = 2 G M Λ`, `t = 4π T / Λ`, the inputs give the
one-loop law to this order as `x = massOfTemp a γ t = 1/t − a t − γ t³`, with
`a = 6ζ`. `massOfTemp` is a definition taken from the inputs. At large
species number this is the leading order, and no re-expansion in `a` or `γ`
is made.

A turnover here is a fold of `x` as a function of `t`: a temperature at
which the mass stops decreasing. For `γ < 0` that is a minimum mass, beyond
which a second, hotter branch has mass increasing with temperature. It is
not the maximum of the temperature as a function of the mass studied in
`EvaporationTurnoverNoGo`. The critical mass is `x = 2`; that
identification is the one made there and is not restated as a theorem here.

## Derived here

* `a ≥ 0`, `γ ≥ 0`: the mass is strictly decreasing in the temperature at
  every temperature; there is no turnover
  (`massOfTemp_strictAntiOn_of_nonneg`). For scalar-dominated content
  (`n₀ ≥ 2 nh`) this holds for every multiplier `ρ ≥ 0` (`scalar_dominated_strictAntiOn`).
* `a ≥ 0`, `|γ| ≤ 1/3`: on `0 < t ≤ 1` the mass is strictly decreasing in
  the temperature, it has fallen below `x = 2` at `t = 1`, and every mass
  `x ≥ 2` is reached at exactly one temperature of that range
  (`exists_unique_temp`). So the branch connected to large mass is monotone
  and covers every mass at and above `M_c`. Uniqueness is on `0 < t ≤ 1`
  only; nothing is proved for `t > 1`. For any mixed scalar and fermion
  content this holds for `ρ ≤ 210` (`heating_above_critical_of_spread`).
  `210` is the best constant for strict decrease on all of `0 < t ≤ 1`
  uniformly in `a ≥ 0` (`not_strictAntiOn_of_spread_gt`). For pure
  fermion content the exact threshold is `210 (1 + a)`
  (`fermion_strictAntiOn_iff`), which is `259` at `a = 7/30`. Neither is the
  value at which the minimum mass reaches `x = 2`.
* The input values for two real scalars and one two-component fermion
  cancel (`cutoffGamma_chiral_multiplet`), as a cubic curvature term must
  in a supersymmetric multiplet. This is a check on the inputs.
* The size is not regulator independent: for pure fermion content at
  `α = 1` (`a = 7/30`) and an assumed `ρ = 1500`, every temperature has mass
  above `x = 2`, so any minimum mass is above the critical mass
  (`fermion_broad_regulator_minMass`), and the law is not monotone there
  (`fermion_broad_regulator_turnover`).

## What this does not show

* `γ` is the on-shell value of a local cubic-curvature operator. It is a
  prediction only if the whole gravitational action is induced, that is, if
  no bare cubic term is added at the cutoff. A non-monotone weight
  (Pauli–Villars subtractions) can change its sign, and a weight whose
  inverse moment diverges gives a logarithm in place of `γ`.
* The terms `A_k`, `k ≥ 4`, are not computed, and the series is asymptotic.
  At `M_c` the expansion in `1/(βΛ)²` is at the edge of its range, so a
  turnover found at `t` of order one is outside it.
* The state is the heat-bath state; the energy of the surrounding radiation
  is set aside, as in the first-order law.
-/

namespace SKEFTHawking.EvaporationCutoffTerm

open Set Filter Topology

/-- The mass as a function of the temperature, in reduced variables:
`x = 1/t − a t − γ t³`. -/
noncomputable def massOfTemp (a γ t : ℝ) : ℝ := 1 / t - a * t - γ * t ^ 3

theorem massOfTemp_sub {a γ s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    massOfTemp a γ s - massOfTemp a γ t =
      (t - s) * (1 / (s * t) + a + γ * (s ^ 2 + s * t + t ^ 2)) := by
  unfold massOfTemp
  field_simp
  ring

/-- **No turnover for `a ≥ 0`, `γ ≥ 0`.** The mass is strictly decreasing in
the temperature at every temperature. -/
theorem massOfTemp_strictAntiOn_of_nonneg {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 ≤ γ) :
    StrictAntiOn (massOfTemp a γ) (Ioi 0) := by
  intro s hs t ht hst
  have hs0 : 0 < s := hs
  have ht0 : 0 < t := ht
  rw [← sub_pos, massOfTemp_sub hs0 ht0]
  refine mul_pos (sub_pos.2 hst) ?_
  have h1 : 0 < 1 / (s * t) := by positivity
  have h2 : 0 ≤ γ * (s ^ 2 + s * t + t ^ 2) := by positivity
  linarith

/-- For `a ≥ 0` and negative `γ` the mass is still strictly decreasing in
the temperature up to any `t₀` with `3 |γ| t₀⁴ ≤ 1`. -/
theorem massOfTemp_strictAntiOn_Ioc {a γ t₀ : ℝ} (ha : 0 ≤ a) (ht₀ : 0 < t₀)
    (h : -γ * 3 * t₀ ^ 4 ≤ 1) : StrictAntiOn (massOfTemp a γ) (Ioc 0 t₀) := by
  intro s hs t ht hst
  have hs0 : 0 < s := hs.1
  have ht0 : 0 < t := ht.1
  rw [← sub_pos, massOfTemp_sub hs0 ht0]
  refine mul_pos (sub_pos.2 hst) ?_
  have hst0 : 0 < s * t := mul_pos hs0 ht0
  have hstlt : s * t < t₀ ^ 2 := by nlinarith [ht.2, hs.2]
  have hS : s ^ 2 + s * t + t ^ 2 ≤ 3 * t₀ ^ 2 := by nlinarith [ht.2, hs.2]
  have hS0 : 0 ≤ s ^ 2 + s * t + t ^ 2 := by positivity
  by_cases hγ : 0 ≤ γ
  · have h1 : 0 < 1 / (s * t) := by positivity
    have h2 : 0 ≤ γ * (s ^ 2 + s * t + t ^ 2) := by positivity
    linarith
  · push Not at hγ
    have hinv : 1 / t₀ ^ 2 < 1 / (s * t) := one_div_lt_one_div_of_lt hst0 hstlt
    have hb : -γ * (s ^ 2 + s * t + t ^ 2) ≤ -γ * (3 * t₀ ^ 2) :=
      mul_le_mul_of_nonneg_left hS (by linarith)
    have hc : -γ * (3 * t₀ ^ 2) ≤ 1 / t₀ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith

/-- **Heating at and above the critical mass.** For `a ≥ 0` and
`|γ| ≤ 1/3`: on `0 < t ≤ 1` the mass is strictly decreasing in the
temperature, at `t = 1` it is below `2`, and every `x ≥ 2` is the mass of
exactly one temperature in `0 < t ≤ 1`. Nothing is said about `t > 1`. -/
theorem exists_unique_temp {a γ : ℝ} (ha : 0 ≤ a) (hγ : |γ| ≤ 1 / 3) {x : ℝ}
    (hx : 2 ≤ x) :
    StrictAntiOn (massOfTemp a γ) (Ioc 0 1) ∧ massOfTemp a γ 1 < 2 ∧
      ∃! t, t ∈ Ioc (0 : ℝ) 1 ∧ massOfTemp a γ t = x := by
  obtain ⟨hγl, hγu⟩ := abs_le.1 hγ
  have hanti : StrictAntiOn (massOfTemp a γ) (Ioc 0 1) :=
    massOfTemp_strictAntiOn_Ioc ha one_pos (by nlinarith)
  refine ⟨hanti, by unfold massOfTemp; norm_num; linarith, ?_⟩
  set t₁ : ℝ := 1 / (x + a + 1) with ht₁
  have hden : 0 < x + a + 1 := by linarith
  have ht₁0 : 0 < t₁ := by positivity
  have ht₁1 : t₁ ≤ 1 := by
    rw [ht₁, div_le_one hden]
    linarith
  have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (Icc t₁ 1) :=
    continuousOn_inv₀.mono (fun t ht => (lt_of_lt_of_le ht₁0 ht.1).ne')
  have hpoly : Continuous (fun t : ℝ => a * t + γ * t ^ 3) := by fun_prop
  have hcont : ContinuousOn (massOfTemp a γ) (Icc t₁ 1) := by
    have heq : massOfTemp a γ = fun t : ℝ => t⁻¹ - (a * t + γ * t ^ 3) := by
      funext t
      unfold massOfTemp
      rw [one_div]
      ring
    rw [heq]
    exact hinv.sub hpoly.continuousOn
  have hlow : massOfTemp a γ 1 ≤ x := by
    unfold massOfTemp
    norm_num
    linarith
  have hhigh : x ≤ massOfTemp a γ t₁ := by
    have h1 : 1 / t₁ = x + a + 1 := by rw [ht₁]; field_simp
    have h3 : t₁ ^ 3 ≤ 1 := pow_le_one₀ ht₁0.le ht₁1
    have h3' : 0 ≤ t₁ ^ 3 := by positivity
    unfold massOfTemp
    rw [h1]
    nlinarith
  obtain ⟨t, ht, hxt⟩ := intermediate_value_Icc' ht₁1 hcont ⟨hlow, hhigh⟩
  have htmem : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le ht₁0 ht.1, ht.2⟩
  refine ⟨t, ⟨htmem, hxt⟩, ?_⟩
  rintro s ⟨hs, hxs⟩
  exact hanti.injOn hs htmem (hxs.trans hxt.symm)

/-! ## The coefficient for a field content -/

/-- The sharp-cutoff coefficient for `n₀` real scalars and `nh`
two-component fermions: `(n₀/1260 − nh/630)/(n₀ + nh)`. Input. -/
noncomputable def cutoffGamma (n₀ nh : ℝ) : ℝ := (n₀ / 1260 - nh / 630) / (n₀ + nh)

theorem cutoffGamma_scalar {n : ℝ} (hn : n ≠ 0) : cutoffGamma n 0 = 1 / 1260 := by
  unfold cutoffGamma
  rw [div_eq_div_iff (by simpa using hn) (by norm_num)]
  ring

theorem cutoffGamma_fermion {n : ℝ} (hn : n ≠ 0) : cutoffGamma 0 n = -1 / 630 := by
  unfold cutoffGamma
  rw [div_eq_div_iff (by simpa using hn) (by norm_num)]
  ring

/-- Two real scalars and one two-component fermion cancel. -/
theorem cutoffGamma_chiral_multiplet : cutoffGamma 2 1 = 0 := by
  unfold cutoffGamma
  norm_num

/-- The coefficient is nonnegative exactly when there are at least twice
as many real scalars as two-component fermions. -/
theorem cutoffGamma_nonneg_iff {n₀ nh : ℝ} (hN : 0 < n₀ + nh) :
    0 ≤ cutoffGamma n₀ nh ↔ 2 * nh ≤ n₀ := by
  unfold cutoffGamma
  rw [le_div_iff₀ hN]
  constructor <;> intro h <;> linarith

/-- For mixed scalar and fermion content the sharp-cutoff coefficient lies
between the two pure values. -/
theorem cutoffGamma_bounds {n₀ nh : ℝ} (h₀ : 0 ≤ n₀) (hh : 0 ≤ nh) (hN : 0 < n₀ + nh) :
    -1 / 630 ≤ cutoffGamma n₀ nh ∧ cutoffGamma n₀ nh ≤ 1 / 1260 := by
  unfold cutoffGamma
  constructor
  · rw [le_div_iff₀ hN]; linarith
  · rw [div_le_iff₀ hN]; linarith

/-- **No turnover for scalar-dominated content.** With at least twice as
many real scalars as two-component fermions, the mass is strictly decreasing
in the temperature at every temperature, for every multiplier `ρ ≥ 0`. -/
theorem scalar_dominated_strictAntiOn {n₀ nh a ρ : ℝ} (hN : 0 < n₀ + nh)
    (hdom : 2 * nh ≤ n₀) (ha : 0 ≤ a) (hρ0 : 0 ≤ ρ) :
    StrictAntiOn (massOfTemp a (ρ * cutoffGamma n₀ nh)) (Ioi 0) :=
  massOfTemp_strictAntiOn_of_nonneg ha
    (mul_nonneg hρ0 ((cutoffGamma_nonneg_iff hN).2 hdom))

/-- **No turnover on the branch that covers the masses at and above the
critical mass, for `ρ ≤ 210`,** for any mixed scalar and fermion content and
any `a ≥ 0`: on `0 < t ≤ 1` the mass is strictly decreasing in the
temperature, it is below `2` at `t = 1`, and every `x ≥ 2` is reached at
exactly one temperature of that range. `210` is the best constant for strict
decrease on all of `0 < t ≤ 1` uniformly in `a ≥ 0` (`not_strictAntiOn_of_spread_gt`); it is
not the value at which the minimum mass reaches `x = 2`. -/
theorem heating_above_critical_of_spread {n₀ nh a ρ : ℝ} (h₀ : 0 ≤ n₀) (hh : 0 ≤ nh)
    (hN : 0 < n₀ + nh) (ha : 0 ≤ a) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 210) {x : ℝ} (hx : 2 ≤ x) :
    StrictAntiOn (massOfTemp a (ρ * cutoffGamma n₀ nh)) (Ioc 0 1) ∧
      massOfTemp a (ρ * cutoffGamma n₀ nh) 1 < 2 ∧
      ∃! t, t ∈ Ioc (0 : ℝ) 1 ∧ massOfTemp a (ρ * cutoffGamma n₀ nh) t = x := by
  obtain ⟨hl, hu⟩ := cutoffGamma_bounds h₀ hh hN
  refine exists_unique_temp ha (abs_le.2 ⟨?_, ?_⟩) hx <;> nlinarith

/-- **`210` is the best constant.** For pure fermion content at `a = 0`, strict
decrease on `0 < t ≤ 1` fails for every `ρ > 210`: the mass at
`t = (2ρ + 210)/(3ρ)` is not above the mass at `t = 1`. -/
theorem not_strictAntiOn_of_spread_gt {ρ : ℝ} (hρ : 210 < ρ) :
    ¬ StrictAntiOn (massOfTemp 0 (ρ * (-1 / 630))) (Ioc 0 1) := by
  intro h
  have hρ0 : 0 < ρ := by linarith
  set s : ℝ := (2 * ρ + 210) / (3 * ρ) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by rw [hs, div_lt_one (by positivity)]; linarith
  have hρs : ρ * s = (2 * ρ + 210) / 3 := by rw [hs]; field_simp
  have hlt := h ⟨hs0, hs1.le⟩ ⟨one_pos, le_refl _⟩ hs1
  have hsub := massOfTemp_sub (a := 0) (γ := ρ * (-1 / 630)) hs0 one_pos
  have hfac : 1 / (s * 1) + 0 + ρ * (-1 / 630) * (s ^ 2 + s * 1 + 1 ^ 2) ≤ 0 := by
    have h1 : 630 ≤ ρ * s * (s ^ 2 + s + 1) := by
      have h3 : 210 ≤ ρ * s * s ^ 2 := by
        have : ρ * s * s ^ 2 - 210 = ρ * ((s - 1) ^ 2 * (s + 2)) + (3 * (ρ * s) - 2 * ρ - 210) := by
          ring
        have h0 : 0 ≤ ρ * ((s - 1) ^ 2 * (s + 2)) := by positivity
        rw [hρs] at this
        linarith
      have h4 : 3 * s ^ 2 ≤ s ^ 2 + s + 1 := by nlinarith
      have : ρ * s * (3 * s ^ 2) ≤ ρ * s * (s ^ 2 + s + 1) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      linarith
    have h2 : 1 / (s * 1) = 1 / s := by rw [mul_one]
    rw [h2, div_add' _ _ _ hs0.ne', div_add' _ _ _ hs0.ne', div_le_iff₀ hs0]
    nlinarith
  have : massOfTemp 0 (ρ * (-1 / 630)) s - massOfTemp 0 (ρ * (-1 / 630)) 1 ≤ 0 := by
    rw [hsub]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hfac
  linarith

/-- **The exact threshold for pure fermion content.** For every `a` and every
`ρ ≥ 0`, the mass is strictly decreasing in the temperature on all of
`0 < t ≤ 1` exactly when `ρ ≤ 210 (1 + a)`. At `a = 0` this is `210`; at the
value `a = 7/30` of the inputs at `α = 1` it is `259`. -/
theorem fermion_strictAntiOn_iff {nh a ρ : ℝ} (hh : 0 < nh) (hρ0 : 0 ≤ ρ) :
    StrictAntiOn (massOfTemp a (ρ * cutoffGamma 0 nh)) (Ioc 0 1) ↔ ρ ≤ 210 * (1 + a) := by
  rw [cutoffGamma_fermion hh.ne']
  constructor
  · intro h
    have hpt : ∀ s ∈ Ioo (0 : ℝ) 1, ρ / 630 * (s ^ 2 + s + 1) ≤ s⁻¹ + a := by
      intro s hs
      have hlt := h ⟨hs.1, hs.2.le⟩ ⟨one_pos, le_rfl⟩ hs.2
      rw [← sub_pos, massOfTemp_sub hs.1 one_pos] at hlt
      have := pos_of_mul_pos_right hlt (sub_pos.2 hs.2).le
      simp only [mul_one, one_div, one_pow] at this
      linarith
    have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), ρ / 630 * (s ^ 2 + s + 1) ≤ s⁻¹ + a :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT one_pos) hpt
    have hl : Tendsto (fun s : ℝ => ρ / 630 * (s ^ 2 + s + 1)) (𝓝[<] 1)
        (𝓝 (ρ / 630 * (1 ^ 2 + 1 + 1))) :=
      ((by fun_prop : Continuous fun s : ℝ => ρ / 630 * (s ^ 2 + s + 1)).tendsto 1).mono_left
        nhdsWithin_le_nhds
    have hr : Tendsto (fun s : ℝ => s⁻¹ + a) (𝓝[<] 1) (𝓝 (1⁻¹ + a)) :=
      ((tendsto_inv₀ one_ne_zero).add_const a).mono_left nhdsWithin_le_nhds
    have := le_of_tendsto_of_tendsto hl hr hev
    norm_num at this
    linarith
  · intro hρ s hs t ht hst
    rw [← sub_pos, massOfTemp_sub hs.1 ht.1]
    refine mul_pos (sub_pos.2 hst) ?_
    have hs1 : s < 1 := hst.trans_le ht.2
    have hst1 : s * t < 1 := by nlinarith [hs.1, ht.1, ht.2]
    have h1 : 1 < 1 / (s * t) := (one_lt_div (mul_pos hs.1 ht.1)).2 hst1
    have hS : s ^ 2 + s * t + t ^ 2 ≤ 3 := by nlinarith [hs.1, ht.1, ht.2]
    have h2 : ρ * (s ^ 2 + s * t + t ^ 2) ≤ 210 * (1 + a) * 3 := by
      have : ρ * (s ^ 2 + s * t + t ^ 2) ≤ ρ * 3 := mul_le_mul_of_nonneg_left hS hρ0
      linarith
    linarith
/-- **The size depends on the regulator.** For fermion content (`a = 7/30`)
and `ρ = 1500` the law is not monotone above `x = 2`: the hotter of two
states with masses above `M_c` is the heavier. Both lie on the hot branch,
at temperatures where the expansion is not controlled. -/
theorem fermion_broad_regulator_turnover :
    2 ≤ massOfTemp (7 / 30) (1500 * (-1 / 630)) (13 / 20) ∧
      massOfTemp (7 / 30) (1500 * (-1 / 630)) (13 / 20) <
        massOfTemp (7 / 30) (1500 * (-1 / 630)) (7 / 10) := by
  unfold massOfTemp
  constructor <;> norm_num

/-- For fermion content and `ρ = 1500` every temperature has `x > 2`, so any
minimum mass is above the critical mass. -/
theorem fermion_broad_regulator_minMass {t : ℝ} (ht : 0 < t) :
    2 < massOfTemp (7 / 30) (1500 * (-1 / 630)) t := by
  unfold massOfTemp
  have key : 0 < 1 - 2 * t - 7 / 30 * t ^ 2 + 50 / 21 * t ^ 4 := by
    nlinarith [sq_nonneg (t - 5 / 8), sq_nonneg (t ^ 2 - 25 / 64), sq_nonneg (t + 5 / 8),
      mul_nonneg (sq_nonneg (t - 5 / 8)) (sq_nonneg (t + 5 / 8))]
  have h : 1 / t - 7 / 30 * t - 1500 * (-1 / 630) * t ^ 3 - 2
      = (1 - 2 * t - 7 / 30 * t ^ 2 + 50 / 21 * t ^ 4) / t := by
    field_simp; ring
  have : 0 < (1 - 2 * t - 7 / 30 * t ^ 2 + 50 / 21 * t ^ 4) / t := div_pos key ht
  linarith

/-! ## The regulator spread -/

/-- **The spread is at least one.** For weights `p i ≥ 0` summing to one
and positive scales `u i`, `(Σ p u)(Σ p/u) ≥ 1`. This is the form of
`E[u] · E[1/u] ≥ 1` for finitely many scales. -/
theorem spread_ge_one {ι : Type*} (S : Finset ι) (p u : ι → ℝ) (hp : ∀ i ∈ S, 0 ≤ p i)
    (hu : ∀ i ∈ S, 0 < u i) (hsum : ∑ i ∈ S, p i = 1) :
    1 ≤ (∑ i ∈ S, p i * u i) * (∑ i ∈ S, p i / u i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => √(p i * u i)) (fun i => √(p i / u i))
  have h1 : ∑ i ∈ S, √(p i * u i) * √(p i / u i) = 1 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Real.sqrt_mul (mul_nonneg (hp i hi) (hu i hi).le)]
    have : p i * u i * (p i / u i) = p i ^ 2 := by
      have := (hu i hi).ne'
      field_simp
    rw [this, Real.sqrt_sq (hp i hi)]
  have h2 : ∑ i ∈ S, √(p i * u i) ^ 2 = ∑ i ∈ S, p i * u i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (mul_nonneg (hp i hi) (hu i hi).le)
  have h3 : ∑ i ∈ S, √(p i / u i) ^ 2 = ∑ i ∈ S, p i / u i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (div_nonneg (hp i hi) (hu i hi).le)
  rw [h1, h2, h3] at hcs
  simpa using hcs

end SKEFTHawking.EvaporationCutoffTerm
