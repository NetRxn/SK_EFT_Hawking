import SKEFTHawking.BHThermodynamicsFourLaws
import Mathlib

/-!
# The first-order evaporation law: where it turns over, and what it leaves open

Whether a black hole on an induced-gravity substrate changes from heating to
cooling at the critical mass `M_c` of `BHThermodynamicsFourLaws`.

## Inputs (taken from the literature, not derived here)

* **The first-order law.** `T = T_H(M) · [1 + σ G / (8π (G M)²)]` with
  `T_H(M) = 1/(8π G M)`: Fursaev, Phys. Rev. D 51, 5352 (hep-th/9412161),
  Eq. (24), with `G` restored. It follows from extremality of the one-loop
  free energy of massless fields in the mass parameter, for a hole in
  equilibrium with its radiation (Hartle–Hawking state). `M` is the total
  energy of the hole together with that radiation. The evaporating (Unruh)
  state is not covered. The source states that the one-loop approximation
  is not reliable where this law turns over.
* **The coefficient.** `σ = (−N₀ − (7/4) N_{1/2} + 13 N₁ − 212 N₂)/45`:
  Fursaev Eq. (16) with its spin-3/2 term (`+(233/4) N_{3/2}`) set to zero,
  and `N_{1/2}` counting two-component fermions.
* **The induced coupling.** `G Λ² = 12π α / N` with
  `N = N₀ + N_{1/2} − 4 N₁`: the heat-kernel count for minimally coupled
  scalars and a proper-time cutoff, in which a two-component fermion weighs
  as one real scalar and a vector as minus four. Another regulator rescales
  `Λ²` by a factor of order one, which `α` (the `α_ADW` of `ADWParams`)
  absorbs. Graviton loops are left out of `N`, as subleading in `1/N`; the
  graviton thresholds of §2 sit at `N ≈ 24`, where that is a rough guide.
  All content statements assume `N > 0`.
* **Fermion counting.** Fermion figures below use the two-component count.
  `LinearizedEFE.G_N_sakharov` and `ADWParams.N_f` document `N_f` as a Dirac
  flavour count; read that way with the same formula for `G`, `ζ = 7α/90`,
  and at `α = 1` the correction at `M_c` is `7/60`, the maximum is at
  `0.59 M_c`, and the bound on `α` is `20/7`
  (`heating_above_critical_dirac_iff`).
* **The critical mass.** `G M_c = 1/Λ` (`G_N_emerg_eval_mul_M_c_eq_inv_cutoff`).

## Derived here

With `x = 2 G M Λ` (so `x = 2 M / M_c`) and `ζ = −σ G Λ² / (12π)` the law is
`T = (Λ/4π) · reducedTemp ζ x`, `reducedTemp ζ x = (1 − 6ζ/x²)/x`.

* §1 **Where the first-order law turns over.** `reducedTemp ζ` is strictly
  decreasing on `x ≥ 2` exactly when `ζ ≤ 2/9` (`heating_above_critical_iff`).
  For `ζ > 0` its unique maximum is at `x² = 18 ζ`, where the correction is
  one third of the Hawking term (`reducedTemp_lt_max`, `correction_at_max`).
  At `α = 1`, for pure scalar or pure fermion content, that is
  `M ≈ 0.32 M_c` or `0.42 M_c`: taken literally the law does cool below
  those masses, at a correction of one third, where the source itself says
  it is unreliable. The maximum moves up to `M_c` as `α ζ` approaches `2/9`.
* §2 **Field content.** `ζ = 1/45` (scalars), `7/180` (fermions); `ζ` is
  homogeneous of degree zero in the content, so the species number cancels.
  For matter of spin at most one with a positive induced coupling
  `ζ ≤ 7/180 < 2/9`, for any vector weight `≥ −4` in the species count.
  The exact condition is `zeta_le_two_ninths_iff`. It fails when a graviton
  loop is included and the matter content is small (fewer than `212/9`
  scalars or `848/33` fermions per graviton), and for scalars with curvature
  coupling `3/20 < ξ < 1/6`.
* §3 **Bridge** to `ADWParams`, `M_c` and `classify`.
* §4 **Truncation dependence.** Three ways of writing the same first-order
  result: `reducedTemp` (maximum at `x² = 18ζ`), the source's β-form
  (`betaFormTemp`, maximum at `x² = 6ζ`), and the relation solved for the
  mass (`inverseSeriesTemp`, no maximum). They differ by `O(ζ²/x⁵)`.
* §5 **What cooling below `M_c` would take.** In the family
  `(1 − a/x² − c/x⁴)/x` the maximum is at or above `x = 2` exactly when
  `16 ≤ 12 a + 5 c`. The member with equality cools from `x = 2` down to a
  zero-temperature state at positive mass.
* §6 **What forces cooling.** A zero-temperature state at positive mass
  below `M_c`, with continuity, forces a maximum between it and `M_c`.
* §7 **No kinematic obstruction.** Every law not exceeding Hawking's is
  the surface-gravity temperature of a Reissner–Nordström-form lapse of the
  same mass parameter.

## What this does not show

* Nothing here says what a hole below `M_c` does.
* The coefficient `c` of §5 is the next order in `1/x²`. On an
  induced-gravity substrate it receives cutoff terms from the same one-loop
  determinant that induces `G`; it is scheme dependent and is not computed
  here. The cooling member needs `c ≈ 2.9` (scalars) or `2.6` (fermions):
  an 18 or 16.5 per cent correction at `M_c`, against a first-order
  correction of 3.3 or 5.8 per cent, and more than 48 times `a²`
  (`coolingCoefficient_gt`), with the sign opposite to that of the
  `1/x⁴` term of the β-form. It is exhibited to show what cooling at `M_c`
  costs, not as a candidate.
* At `M_c` the horizon curvature is at the cutoff scale, so the expansion in
  `1/x²` is at the edge of its range there, and the input law assumes
  massless fields.
* The lapses of §7 solve no field equation, and with the root ratio varying
  along the family the temperature is not `dM/dS` of an area entropy. They
  show only that neither law is excluded by the form of a static metric.

All statements are about explicit functions of `x`.
-/

namespace SKEFTHawking.EvaporationTurnoverNoGo

open Real Set
open SKEFTHawking.BHThermodynamicsFourLaws

/-! ## §1 — The reduced first-order law and its turning point -/

/-- The first-order temperature in units of `Λ/4π`, as a function of
`x = 2 G M Λ`. The Hawking term is `1/x`; `6ζ/x²` is the relative
first-order correction. -/
noncomputable def reducedTemp (ζ x : ℝ) : ℝ := (1 - 6 * ζ / x ^ 2) / x

theorem reducedTemp_sub {ζ x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    reducedTemp ζ x - reducedTemp ζ y =
      (y - x) * (x ^ 2 * y ^ 2 - 6 * ζ * (x ^ 2 + x * y + y ^ 2)) / (x ^ 3 * y ^ 3) := by
  unfold reducedTemp
  field_simp
  ring

/-- Above the turning point the law decreases: larger mass, lower temperature. -/
theorem reducedTemp_lt_of_lt {ζ x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (h : 18 * ζ ≤ x ^ 2) : reducedTemp ζ y < reducedTemp ζ x := by
  have hy : 0 < y := hx.trans hxy
  rw [← sub_pos, reducedTemp_sub hx hy]
  refine div_pos (mul_pos (sub_pos.2 hxy) ?_) (by positivity)
  have hS : x ^ 2 + x * y + y ^ 2 < 3 * y ^ 2 := by nlinarith
  have hS0 : 0 ≤ x ^ 2 + x * y + y ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_right h hS0
  have h2 := mul_lt_mul_of_pos_left hS (pow_pos hx 2)
  nlinarith

/-- Below the turning point the law increases: larger mass, higher temperature. -/
theorem reducedTemp_lt_of_lt_below {ζ x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (h : y ^ 2 ≤ 18 * ζ) : reducedTemp ζ x < reducedTemp ζ y := by
  have hy : 0 < y := hx.trans hxy
  rw [← sub_neg, reducedTemp_sub hx hy]
  refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.2 hxy) ?_) (by positivity)
  have hS : 3 * x ^ 2 < x ^ 2 + x * y + y ^ 2 := by nlinarith
  have hS0 : 0 ≤ x ^ 2 + x * y + y ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_right h hS0
  have h2 := mul_lt_mul_of_pos_left hS (pow_pos hy 2)
  nlinarith

theorem reducedTemp_strictAntiOn {ζ c : ℝ} (hc : 0 < c) (h : 18 * ζ ≤ c ^ 2) :
    StrictAntiOn (reducedTemp ζ) (Ici c) := by
  intro x hx y _ hxy
  have hx0 : 0 < x := lt_of_lt_of_le hc hx
  exact reducedTemp_lt_of_lt hx0 hxy (h.trans (by nlinarith [mem_Ici.1 hx]))

/-- Below the turning point; the range includes `x² < 6ζ`, where the law is negative. -/
theorem reducedTemp_strictMonoOn {ζ c : ℝ} (h : c ^ 2 ≤ 18 * ζ) :
    StrictMonoOn (reducedTemp ζ) (Ioc 0 c) := by
  intro x hx y hy hxy
  exact reducedTemp_lt_of_lt_below hx.1 hxy
    (le_trans (by nlinarith [hy.1, hy.2]) h)

/-- With a correction of the opposite sign (`ζ ≤ 0`) there is no maximum:
the hole heats at every mass. -/
theorem reducedTemp_strictAntiOn_of_nonpos {ζ : ℝ} (hζ : ζ ≤ 0) :
    StrictAntiOn (reducedTemp ζ) (Ioi 0) := by
  intro x hx y _ hxy
  exact reducedTemp_lt_of_lt hx hxy (by nlinarith [sq_nonneg x])

/-- **The no-go and its exact failure condition.** The first-order law is
strictly decreasing in mass on the whole range `x ≥ 2` (masses at and above
`M_c`) if and only if `ζ ≤ 2/9`. -/
theorem heating_above_critical_iff (ζ : ℝ) :
    StrictAntiOn (reducedTemp ζ) (Ici 2) ↔ ζ ≤ 2 / 9 := by
  constructor
  · intro h
    by_contra hζ
    push Not at hζ
    have h18 : (0 : ℝ) ≤ 18 * ζ := by linarith
    have hm : (2 : ℝ) < √(18 * ζ) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    have hsq : √(18 * ζ) ^ 2 = 18 * ζ := Real.sq_sqrt h18
    have h1 := h (mem_Ici.2 le_rfl) (mem_Ici.2 hm.le) hm
    have h2 := reducedTemp_lt_of_lt_below (ζ := ζ) (by norm_num : (0 : ℝ) < 2) hm hsq.le
    exact lt_asymm h1 h2
  · intro h
    exact reducedTemp_strictAntiOn (by norm_num) (by linarith)

/-- **Unique maximum.** For `ζ > 0` the law is largest at `x = √(18 ζ)`
and strictly smaller at every other positive `x`. -/
theorem reducedTemp_lt_max {ζ x : ℝ} (hζ : 0 < ζ) (hx : 0 < x)
    (hne : x ≠ √(18 * ζ)) : reducedTemp ζ x < reducedTemp ζ (√(18 * ζ)) := by
  have h18 : (0 : ℝ) < 18 * ζ := by linarith
  have hm : 0 < √(18 * ζ) := Real.sqrt_pos.2 h18
  have hsq : √(18 * ζ) ^ 2 = 18 * ζ := Real.sq_sqrt h18.le
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact reducedTemp_lt_of_lt_below hx hlt hsq.le
  · exact reducedTemp_lt_of_lt hm hgt hsq.ge

/-- At the maximum the first-order correction is exactly one third of the
Hawking term, whatever `ζ` is. -/
theorem correction_at_max {ζ : ℝ} (hζ : 0 < ζ) :
    6 * ζ / √(18 * ζ) ^ 2 = 1 / 3 := by
  rw [Real.sq_sqrt (by linarith)]
  rw [div_eq_div_iff (by linarith) (by norm_num)]
  ring

/-- The maximum lies strictly below `x = 2` exactly when `ζ < 2/9`. -/
theorem max_lt_two_iff (ζ : ℝ) : √(18 * ζ) < 2 ↔ ζ < 2 / 9 := by
  rw [Real.sqrt_lt' (by norm_num)]
  constructor <;> intro h <;> linarith

/-- The correction at `x = 2` (the critical mass): `3ζ/2`. -/
theorem correction_at_critical (ζ : ℝ) : 6 * ζ / (2 : ℝ) ^ 2 = 3 * ζ / 2 := by ring

/-! ## §2 — Field content -/

/-- Fursaev's coefficient `σ` (Eq. 16) for `n₀` real scalars, `nh`
two-component fermions, `n₁` vectors and `n₂` gravitons, with the spin-3/2
term of that equation set to zero. Input. The weight
`7/4` is the two-component (Majorana or Weyl) value of the convention the
paper cites; a Dirac field counts as two. -/
noncomputable def sigma (n₀ nh n₁ n₂ : ℝ) : ℝ :=
  (-n₀ - 7 / 4 * nh + 13 * n₁ - 212 * n₂) / 45

/-- The matter species count entering the induced coupling
`G Λ² = 12π α / N`, for minimally coupled scalars and a proper-time cutoff.
Input. The vector weight `−4` includes the contact term; see
`zeta_le_of_vector_weight` for other weights. Graviton loops are not counted
in `N`: they are suppressed by `1/N` relative to the matter loops. -/
def effectiveSpecies (n₀ nh n₁ : ℝ) : ℝ := n₀ + nh - 4 * n₁

/-- `ζ = −σ/N`: the first-order coefficient at `α = 1`. -/
noncomputable def zeta (n₀ nh n₁ n₂ : ℝ) : ℝ :=
  -sigma n₀ nh n₁ n₂ / effectiveSpecies n₀ nh n₁

theorem zeta_scalar {n : ℝ} (hn : n ≠ 0) : zeta n 0 0 0 = 1 / 45 := by
  unfold zeta sigma effectiveSpecies
  rw [div_eq_div_iff (by simpa using hn) (by norm_num)]
  ring

theorem zeta_fermion {n : ℝ} (hn : n ≠ 0) : zeta 0 n 0 0 = 7 / 180 := by
  unfold zeta sigma effectiveSpecies
  rw [div_eq_div_iff (by simpa using hn) (by norm_num)]
  ring

/-- **The species number cancels.** Multiplying the whole content by a
common factor leaves `ζ` unchanged. -/
theorem zeta_smul {k : ℝ} (hk : k ≠ 0) (n₀ nh n₁ n₂ : ℝ) :
    zeta (k * n₀) (k * nh) (k * n₁) (k * n₂) = zeta n₀ nh n₁ n₂ := by
  unfold zeta sigma effectiveSpecies
  by_cases hN : n₀ + nh - 4 * n₁ = 0
  · have : k * n₀ + k * nh - 4 * (k * n₁) = 0 := by linear_combination k * hN
    rw [hN, this]
    simp
  · have : k * n₀ + k * nh - 4 * (k * n₁) ≠ 0 := by
      have : k * n₀ + k * nh - 4 * (k * n₁) = k * (n₀ + nh - 4 * n₁) := by ring
      rw [this]
      exact mul_ne_zero hk hN
    rw [div_eq_div_iff this hN]
    ring

/-- **The exact condition on the content.** With a positive induced
coupling, `ζ ≤ 2/9` (the no-go of §1) holds exactly when
`4 n₀ + 7 nh + 848 n₂ ≤ 40 N + 52 n₁`. -/
theorem zeta_le_two_ninths_iff {n₀ nh n₁ n₂ : ℝ} (hN : 0 < effectiveSpecies n₀ nh n₁) :
    zeta n₀ nh n₁ n₂ ≤ 2 / 9 ↔
      4 * n₀ + 7 * nh + 848 * n₂ ≤ 40 * effectiveSpecies n₀ nh n₁ + 52 * n₁ := by
  unfold zeta sigma
  rw [div_le_iff₀ hN]
  constructor <;> intro h <;> linarith

/-- Mixed scalar and fermion content: `ζ` lies between the two pure values. -/
theorem zeta_mixed_bounds {n₀ nh : ℝ} (h₀ : 0 ≤ n₀) (hh : 0 ≤ nh) (hN : 0 < n₀ + nh) :
    1 / 45 ≤ zeta n₀ nh 0 0 ∧ zeta n₀ nh 0 0 ≤ 7 / 180 := by
  unfold zeta sigma effectiveSpecies
  have hN' : 0 < n₀ + nh - 4 * 0 := by linarith
  constructor
  · rw [le_div_iff₀ hN']; linarith
  · rw [div_le_iff₀ hN']; linarith

/-- **Vectors do not reach the threshold.** For every matter content of
spin at most one with a positive induced coupling, and no graviton loop,
`ζ ≤ 7/180`. -/
theorem zeta_le {n₀ nh n₁ : ℝ} (h₀ : 0 ≤ n₀) (h₁ : 0 ≤ n₁)
    (hN : 0 < effectiveSpecies n₀ nh n₁) : zeta n₀ nh n₁ 0 ≤ 7 / 180 := by
  unfold zeta sigma
  rw [div_le_iff₀ hN]
  unfold effectiveSpecies
  linarith

theorem zeta_lt_two_ninths {n₀ nh n₁ : ℝ} (h₀ : 0 ≤ n₀) (h₁ : 0 ≤ n₁)
    (hN : 0 < effectiveSpecies n₀ nh n₁) : zeta n₀ nh n₁ 0 < 2 / 9 :=
  lt_of_le_of_lt (zeta_le h₀ h₁ hN) (by norm_num)

/-- The bound `ζ ≤ 7/180` does not depend on the reading of the vector
contact term: it holds for every vector weight `w ≥ −4` in the species
count, in particular for `w = 2` (contact term dropped). -/
theorem zeta_le_of_vector_weight {n₀ nh n₁ w : ℝ} (h₀ : 0 ≤ n₀) (h₁ : 0 ≤ n₁)
    (hw : -4 ≤ w) (hN : 0 < n₀ + nh + w * n₁) :
    -sigma n₀ nh n₁ 0 / (n₀ + nh + w * n₁) ≤ 7 / 180 := by
  unfold sigma
  rw [div_le_iff₀ hN]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ w + 4) h₁]

/-- Enough vectors make the correction positive: the temperature then lies
above Hawking's and there is no maximum at any mass. -/
theorem zeta_neg_iff {n₀ nh n₁ : ℝ} (hN : 0 < effectiveSpecies n₀ nh n₁) :
    zeta n₀ nh n₁ 0 < 0 ↔ 4 * n₀ + 7 * nh < 52 * n₁ := by
  unfold zeta sigma
  rw [div_lt_iff₀ hN, zero_mul]
  constructor <;> intro h <;> linarith

/-- **One graviton loop, scalar matter.** The no-go holds exactly when
there are at least `212/9 ≈ 23.6` scalars. With fewer, the graviton term
moves the first-order maximum above `x = 2`. -/
theorem graviton_scalar_iff {n : ℝ} (hn : 0 < n) : zeta n 0 0 1 ≤ 2 / 9 ↔ 212 / 9 ≤ n := by
  rw [zeta_le_two_ninths_iff (by unfold effectiveSpecies; linarith)]
  unfold effectiveSpecies
  constructor <;> intro h <;> linarith

/-- **One graviton loop, fermion matter.** The no-go holds exactly when
there are at least `848/33 ≈ 25.7` two-component fermions. -/
theorem graviton_fermion_iff {n : ℝ} (hn : 0 < n) : zeta 0 n 0 1 ≤ 2 / 9 ↔ 848 / 33 ≤ n := by
  rw [zeta_le_two_ninths_iff (by unfold effectiveSpecies; linarith)]
  unfold effectiveSpecies
  constructor <;> intro h <;> linarith

/-- **Non-minimal coupling.** A scalar with curvature coupling `ξ < 1/6`
has the same `σ` on a Ricci-flat background and weight `1 − 6ξ` in the
species count (input), so `ζ = (1/45)/(1 − 6ξ)`. The no-go holds exactly
for `ξ ≤ 3/20`; it fails as conformal coupling is approached, where the
field induces no Einstein term. -/
theorem nonminimal_scalar_iff {ξ : ℝ} (hξ : ξ < 1 / 6) :
    (1 / 45 : ℝ) / (1 - 6 * ξ) ≤ 2 / 9 ↔ ξ ≤ 3 / 20 := by
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- **No-go for field content.** For every matter content of spin at most
one with a positive induced coupling, the first-order law is strictly
decreasing on `x ≥ 2`. -/
theorem heating_above_critical_of_content {n₀ nh n₁ : ℝ} (h₀ : 0 ≤ n₀) (h₁ : 0 ≤ n₁)
    (hN : 0 < effectiveSpecies n₀ nh n₁) :
    StrictAntiOn (reducedTemp (zeta n₀ nh n₁ 0)) (Ici 2) :=
  (heating_above_critical_iff _).2 (zeta_lt_two_ninths h₀ h₁ hN).le

/-- With `α_ADW = α` and scalar content the no-go holds exactly for `α ≤ 10`. -/
theorem heating_above_critical_scalar_iff (α : ℝ) :
    StrictAntiOn (reducedTemp (α * (1 / 45))) (Ici 2) ↔ α ≤ 10 := by
  rw [heating_above_critical_iff]
  constructor <;> intro h <;> linarith

/-- With `α_ADW = α` and fermion content the no-go holds exactly for `α ≤ 40/7`. -/
theorem heating_above_critical_fermion_iff (α : ℝ) :
    StrictAntiOn (reducedTemp (α * (7 / 180))) (Ici 2) ↔ α ≤ 40 / 7 := by
  rw [heating_above_critical_iff]
  constructor <;> intro h <;> linarith

/-- Counting `N_f` Dirac flavours with `G Λ² = 12π α / N_f` taken as given
(the convention documented on `LinearizedEFE.G_N_sakharov`): each flavour is
two two-component fermions in `σ`, so `ζ = 7α/90` and the no-go holds exactly
for `α ≤ 20/7`. -/
theorem heating_above_critical_dirac_iff (α : ℝ) :
    StrictAntiOn (reducedTemp (α * (7 / 90))) (Ici 2) ↔ α ≤ 20 / 7 := by
  rw [heating_above_critical_iff]
  constructor <;> intro h <;> linarith

/-- Size of the correction at the critical mass: `1/30` for scalars and
`7/120` for fermions, at `α = 1`. -/
theorem correction_at_critical_values :
    6 * (1 / 45 : ℝ) / 2 ^ 2 = 1 / 30 ∧ 6 * (7 / 180 : ℝ) / 2 ^ 2 = 7 / 120 := by
  constructor <;> norm_num

/-! ## §3 — Bridge to the physical law and to `M_c` -/

/-- Fursaev's first-order law with `G` restored. Input. -/
noncomputable def firstOrderTemp (G σ M : ℝ) : ℝ :=
  1 / (8 * π * G * M) * (1 + σ * G / (8 * π * (G * M) ^ 2))

/-- The physical law in reduced form: `x = 2 G M Λ`, `ζ = −σ G Λ²/(12π)`. -/
theorem firstOrderTemp_eq_reduced {G Λ M : ℝ} (σ : ℝ) (hG : 0 < G) (hΛ : 0 < Λ)
    (hM : 0 < M) :
    firstOrderTemp G σ M =
      Λ / (4 * π) * reducedTemp (-(σ * (G * Λ ^ 2)) / (12 * π)) (2 * G * M * Λ) := by
  have hπ : (0 : ℝ) < π := Real.pi_pos
  unfold firstOrderTemp reducedTemp
  field_simp
  ring

/-- The induced coupling in cutoff units: `G Λ² = 12π α / N`. -/
theorem G_N_emerg_eval_mul_cutoff_sq (p : ADWParams) :
    p.G_N_emerg_eval * p.Λ_UV ^ 2 = 12 * π * p.α_ADW / p.N_f := by
  have hΛ : p.Λ_UV ≠ 0 := ne_of_gt p.Λ_pos
  have hN : p.N_f ≠ 0 := ne_of_gt p.N_pos
  unfold ADWParams.G_N_emerg_eval LinearizedEFE.G_N_emerg LinearizedEFE.G_N_sakharov
  field_simp

/-- The reduced variable is twice the mass in units of the critical mass. -/
theorem two_G_M_cutoff_eq (p : ADWParams) (M : ℝ) :
    2 * p.G_N_emerg_eval * M * p.Λ_UV = 2 * (M / M_c p) := by
  have hΛ : p.Λ_UV ≠ 0 := ne_of_gt p.Λ_pos
  have hMc : M_c p ≠ 0 := ne_of_gt (M_c_pos p)
  have h := G_N_emerg_eval_mul_M_c_eq_inv_cutoff p
  have hG : p.G_N_emerg_eval = 1 / (p.Λ_UV * M_c p) := by
    field_simp
    field_simp at h
    linarith
  rw [hG]
  field_simp

/-- **The physical law on the substrate.** On `ADWParams` the first-order
law depends on the species count only through `α · (−σ/N)`, and on the mass
only through `M / M_c`. -/
theorem firstOrderTemp_substrate (p : ADWParams) (σ : ℝ) {M : ℝ} (hM : 0 < M) :
    firstOrderTemp p.G_N_emerg_eval σ M =
      p.Λ_UV / (4 * π) * reducedTemp (p.α_ADW * (-σ / p.N_f)) (2 * (M / M_c p)) := by
  rw [firstOrderTemp_eq_reduced σ p.G_N_emerg_eval_pos p.Λ_pos hM,
    G_N_emerg_eval_mul_cutoff_sq, two_G_M_cutoff_eq]
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hN : p.N_f ≠ 0 := ne_of_gt p.N_pos
  congr 2
  field_simp

/-- **No-go on the substrate.** If `α · (−σ/N) ≤ 2/9`, the first-order
temperature is strictly decreasing in the mass on `M ≥ M_c`: a hole in the
`Schwarzschild` class, or at the boundary, heats as it loses mass. -/
theorem firstOrderTemp_strictAntiOn (p : ADWParams) (σ : ℝ)
    (h : p.α_ADW * (-σ / p.N_f) ≤ 2 / 9) :
    StrictAntiOn (firstOrderTemp p.G_N_emerg_eval σ) (Ici (M_c p)) := by
  intro M hM M' hM' hlt
  have hMc := M_c_pos p
  have hM0 : 0 < M := lt_of_lt_of_le hMc hM
  have hM'0 : 0 < M' := hM0.trans hlt
  rw [firstOrderTemp_substrate p σ hM0, firstOrderTemp_substrate p σ hM'0]
  have hx : (2 : ℝ) ≤ 2 * (M / M_c p) := by
    have : 1 ≤ M / M_c p := (one_le_div hMc).2 hM
    linarith
  have hxy : 2 * (M / M_c p) < 2 * (M' / M_c p) := by
    have := div_lt_div_of_pos_right hlt hMc
    linarith
  have hanti := (heating_above_critical_iff _).2 h
  have := hanti (mem_Ici.2 hx) (mem_Ici.2 (hx.trans hxy.le)) hxy
  exact mul_lt_mul_of_pos_left this (div_pos p.Λ_pos (by positivity))

/-- The no-go for a substrate whose `N_f` is the induced-coupling count
`n₀ + nh − 4 n₁` of a matter content of spin at most one (two-component
fermion count, no graviton loop), for every `α_ADW ≤ 40/7`. For `N_f`
counting Dirac flavours see `heating_above_critical_dirac_iff`. -/
theorem firstOrderTemp_strictAntiOn_of_content (p : ADWParams) {n₀ nh n₁ : ℝ}
    (h₀ : 0 ≤ n₀) (h₁ : 0 ≤ n₁) (hN : p.N_f = effectiveSpecies n₀ nh n₁)
    (hα : p.α_ADW ≤ 40 / 7) :
    StrictAntiOn (firstOrderTemp p.G_N_emerg_eval (sigma n₀ nh n₁ 0)) (Ici (M_c p)) := by
  apply firstOrderTemp_strictAntiOn
  have hNpos : 0 < effectiveSpecies n₀ nh n₁ := hN ▸ p.N_pos
  have hz : -sigma n₀ nh n₁ 0 / p.N_f = zeta n₀ nh n₁ 0 := by rw [hN]; rfl
  rw [hz]
  have hle := zeta_le h₀ h₁ hNpos
  by_cases hz0 : 0 ≤ zeta n₀ nh n₁ 0
  · nlinarith [p.α_pos]
  · push Not at hz0
    nlinarith [p.α_pos]

/-! ## §4 — Truncation dependence: the inverse-series law -/

/-- The first-order result written with the mass as a function of the
temperature and truncated at the same order: `x = 1/t − a t`, with
`a = 6ζ`. Its positive solution is `t = 2/(x + √(x² + 4a))`. It agrees with
`reducedTemp` to first order in `a`; it is a re-expansion, not an exact
solution of that law. -/
noncomputable def inverseSeriesTemp (a x : ℝ) : ℝ := 2 / (x + √(x ^ 2 + 4 * a))

private theorem denom_pos {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    0 < x + √(x ^ 2 + 4 * a) := by
  have : 0 < √(x ^ 2 + 4 * a) := Real.sqrt_pos.2 (by positivity)
  linarith

theorem inverseSeriesTemp_pos {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    0 < inverseSeriesTemp a x :=
  div_pos (by norm_num) (denom_pos ha hx)

/-- The defining relation `a t² + x t = 1`, that is `x = 1/t − a t`. -/
theorem inverseSeriesTemp_relation {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    a * inverseSeriesTemp a x ^ 2 + x * inverseSeriesTemp a x = 1 := by
  have hd := denom_pos ha hx
  have hs : √(x ^ 2 + 4 * a) ^ 2 = x ^ 2 + 4 * a := Real.sq_sqrt (by positivity)
  unfold inverseSeriesTemp
  rw [div_pow, mul_div_assoc', mul_div_assoc', div_add_div _ _ (by positivity) hd.ne',
    div_eq_one_iff_eq (by positivity)]
  nlinarith

/-- **No maximum.** The inverse-series law is strictly decreasing in the
mass at every `x ≥ 0`: it heats all the way down. -/
theorem inverseSeriesTemp_strictAntiOn {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (inverseSeriesTemp a) (Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hdx := denom_pos ha hx0
  have hsq : √(x ^ 2 + 4 * a) ≤ √(y ^ 2 + 4 * a) :=
    Real.sqrt_le_sqrt (by nlinarith)
  unfold inverseSeriesTemp
  exact div_lt_div_of_pos_left (by norm_num) hdx (by linarith)

/-- It never exceeds the Hawking value. -/
theorem inverseSeriesTemp_le_hawking {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    inverseSeriesTemp a x ≤ 1 / x := by
  have hrel := inverseSeriesTemp_relation ha hx.le
  have ht := inverseSeriesTemp_pos ha hx.le
  rw [le_div_iff₀ hx]
  nlinarith [sq_nonneg (inverseSeriesTemp a x)]

/-- **Same first-order data.** The inverse-series law lies above the
first-order law by at most `2a²/x⁵`, a term of second order in `a`. -/
theorem inverseSeriesTemp_sub_reducedTemp {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    0 ≤ inverseSeriesTemp a x - reducedTemp (a / 6) x ∧
      inverseSeriesTemp a x - reducedTemp (a / 6) x ≤ 2 * a ^ 2 / x ^ 5 := by
  have hrel := inverseSeriesTemp_relation ha hx.le
  have ht := inverseSeriesTemp_pos ha hx.le
  have hle := inverseSeriesTemp_le_hawking ha hx
  set t := inverseSeriesTemp a x with ht_def
  have hxt : x * t ≤ 1 := by
    have := (le_div_iff₀ hx).1 hle
    linarith
  have hkey : t - reducedTemp (a / 6) x = a * (1 - (x * t) ^ 2) / x ^ 3 := by
    unfold reducedTemp
    field_simp
    nlinarith
  rw [hkey]
  have hxt0 : 0 ≤ x * t := by positivity
  have h1 : 1 - x * t = a * t ^ 2 := by linarith
  have hx2t2 : (x * t) ^ 2 ≤ 1 := by nlinarith
  constructor
  · exact div_nonneg (mul_nonneg ha.le (by linarith)) (by positivity)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hfac : 1 - (x * t) ^ 2 ≤ 2 * (a * t ^ 2) := by nlinarith
    have hx2 : x ^ 2 * (a * t ^ 2) ≤ a := by nlinarith
    have hx3 : 0 < x ^ 3 := by positivity
    -- a (1 − (xt)²) x⁵ ≤ 2 a² x³  ⟸  (1 − (xt)²) x² ≤ 2a
    have : (1 - (x * t) ^ 2) * x ^ 2 ≤ 2 * a := by nlinarith
    have h5 : x ^ 5 = x ^ 3 * x ^ 2 := by ring
    rw [h5]
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg ha.le hx3.le)]

/-- Fursaev's Eq. (23), `β = 8π (M − σ/(8πM))`, in reduced form:
`1/t = x + a/x`, with `a = 6ζ`. The source's own way of writing the same
first-order result. -/
noncomputable def betaFormTemp (a x : ℝ) : ℝ := x / (x ^ 2 + a)

theorem betaFormTemp_sub {a x y : ℝ} (ha : 0 < a) :
    betaFormTemp a x - betaFormTemp a y =
      (y - x) * (x * y - a) / ((x ^ 2 + a) * (y ^ 2 + a)) := by
  have h1 : x ^ 2 + a ≠ 0 := by positivity
  have h2 : y ^ 2 + a ≠ 0 := by positivity
  unfold betaFormTemp
  field_simp
  ring

/-- The β-form heats above `x² = a = 6ζ`. -/
theorem betaFormTemp_lt_of_lt {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hxy : x < y)
    (h : a ≤ x ^ 2) : betaFormTemp a y < betaFormTemp a x := by
  rw [← sub_pos, betaFormTemp_sub ha]
  exact div_pos (mul_pos (sub_pos.2 hxy) (by nlinarith)) (by positivity)

/-- The β-form cools below `x² = a = 6ζ`: its maximum is at a third of the
`x²` of the maximum of `reducedTemp`. -/
theorem betaFormTemp_lt_of_lt_below {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hxy : x < y)
    (h : y ^ 2 ≤ a) : betaFormTemp a x < betaFormTemp a y := by
  rw [← sub_neg, betaFormTemp_sub ha]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.2 hxy) (by nlinarith))
    (by positivity)

/-- The β-form lies above the first-order law by at most `a²/x⁵`. -/
theorem betaFormTemp_sub_reducedTemp {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    0 ≤ betaFormTemp a x - reducedTemp (a / 6) x ∧
      betaFormTemp a x - reducedTemp (a / 6) x ≤ a ^ 2 / x ^ 5 := by
  have hkey : betaFormTemp a x - reducedTemp (a / 6) x = a ^ 2 / (x ^ 3 * (x ^ 2 + a)) := by
    have h1 : x ^ 2 + a ≠ 0 := by positivity
    unfold betaFormTemp reducedTemp
    field_simp
    ring
  rw [hkey]
  refine ⟨by positivity, ?_⟩
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith [pow_pos hx 3]

/-! ## §5 — Underdetermination: the next-order family -/

/-- A law with the first-order coefficient `a = 6ζ` and a coefficient `c`
at the next order in `1/x²`. The first-order coefficient does not
determine `c`; on an induced-gravity substrate `c` also receives cutoff
terms at one loop, which are not computed here. -/
noncomputable def nextOrderTemp (a c x : ℝ) : ℝ := (1 - a / x ^ 2 - c / x ^ 4) / x

theorem nextOrderTemp_zero (ζ x : ℝ) : nextOrderTemp (6 * ζ) 0 x = reducedTemp ζ x := by
  unfold nextOrderTemp reducedTemp
  simp

/-- Every member differs from the first-order law by exactly `c/x⁵`:
relative to the Hawking term, `c/x⁴`, at most `c/16` on `x ≥ 2`. -/
theorem nextOrderTemp_sub_reducedTemp (a c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    reducedTemp (a / 6) x - nextOrderTemp a c x = c / x ^ 5 := by
  unfold nextOrderTemp reducedTemp
  field_simp
  ring

theorem nextOrderTemp_sub {a c x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    nextOrderTemp a c x - nextOrderTemp a c y =
      (y - x) * (x ^ 4 * y ^ 4 - a * x ^ 2 * y ^ 2 * (x ^ 2 + x * y + y ^ 2)
        - c * (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4)) / (x ^ 5 * y ^ 5) := by
  unfold nextOrderTemp
  field_simp
  ring

theorem nextOrderTemp_lt_of_lt {a c x y : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hx : 0 < x)
    (hxy : x < y) (h : 3 * a * x ^ 2 + 5 * c ≤ x ^ 4) :
    nextOrderTemp a c y < nextOrderTemp a c x := by
  have hy : 0 < y := hx.trans hxy
  rw [← sub_pos, nextOrderTemp_sub hx hy]
  refine div_pos (mul_pos (sub_pos.2 hxy) ?_) (by positivity)
  have hy4 : 0 < y ^ 4 := by positivity
  have hx2 : 0 < x ^ 2 := by positivity
  have hy2 : 0 < y ^ 2 := by positivity
  have hS2 : x ^ 2 + x * y + y ^ 2 < 3 * y ^ 2 := by nlinarith
  have hxy3 : x ^ 3 * y < y ^ 4 := by
    have : x ^ 3 < y ^ 3 := pow_lt_pow_left₀ hxy hx.le (by norm_num)
    nlinarith
  have hx2y2 : x ^ 2 * y ^ 2 < y ^ 4 := by
    have : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy hx.le (by norm_num)
    nlinarith
  have hxy3' : x * y ^ 3 < y ^ 4 := by
    have : 0 < y ^ 3 := by positivity
    nlinarith
  have hx4 : x ^ 4 < y ^ 4 := pow_lt_pow_left₀ hxy hx.le (by norm_num)
  have hS4 : x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4 < 5 * y ^ 4 := by
    linarith
  have h0 := mul_le_mul_of_nonneg_right h hy4.le
  have e1 : a * x ^ 2 * y ^ 2 * (x ^ 2 + x * y + y ^ 2) ≤ a * x ^ 2 * y ^ 2 * (3 * y ^ 2) :=
    mul_le_mul_of_nonneg_left hS2.le (by positivity)
  have e2 : c * (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) ≤ c * (5 * y ^ 4) :=
    mul_le_mul_of_nonneg_left hS4.le hc
  rcases hc.eq_or_lt with hc0 | hcpos
  · rcases ha.eq_or_lt with ha0 | hapos
    · subst hc0; subst ha0
      simp only [zero_mul, sub_zero]
      positivity
    · have e1' : a * x ^ 2 * y ^ 2 * (x ^ 2 + x * y + y ^ 2) <
          a * x ^ 2 * y ^ 2 * (3 * y ^ 2) :=
        mul_lt_mul_of_pos_left hS2 (by positivity)
      nlinarith
  · have e2' : c * (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) < c * (5 * y ^ 4) :=
      mul_lt_mul_of_pos_left hS4 hcpos
    nlinarith

theorem nextOrderTemp_lt_of_lt_below {a c x y : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx : 0 < x) (hxy : x < y) (h : y ^ 4 ≤ 3 * a * y ^ 2 + 5 * c) :
    nextOrderTemp a c x < nextOrderTemp a c y := by
  have hy : 0 < y := hx.trans hxy
  rw [← sub_neg, nextOrderTemp_sub hx hy]
  refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.2 hxy) ?_) (by positivity)
  have hx4 : 0 < x ^ 4 := by positivity
  have hx2 : 0 < x ^ 2 := by positivity
  have hy2 : 0 < y ^ 2 := by positivity
  have hy4 : 0 < y ^ 4 := by positivity
  have hS2 : 3 * x ^ 2 < x ^ 2 + x * y + y ^ 2 := by nlinarith
  have hx3y : x ^ 4 < x ^ 3 * y := by
    have : 0 < x ^ 3 := by positivity
    nlinarith
  have hx2y2 : x ^ 4 < x ^ 2 * y ^ 2 := by
    have : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy hx.le (by norm_num)
    nlinarith
  have hxy3 : x ^ 4 < x * y ^ 3 := by
    have : x ^ 3 < y ^ 3 := pow_lt_pow_left₀ hxy hx.le (by norm_num)
    nlinarith
  have hxy4 : x ^ 4 < y ^ 4 := pow_lt_pow_left₀ hxy hx.le (by norm_num)
  have hS4 : 5 * x ^ 4 < x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4 := by
    linarith
  have h0 := mul_le_mul_of_nonneg_left h hx4.le
  have e1 : a * x ^ 2 * y ^ 2 * (3 * x ^ 2) ≤ a * x ^ 2 * y ^ 2 * (x ^ 2 + x * y + y ^ 2) :=
    mul_le_mul_of_nonneg_left hS2.le (by positivity)
  have e2 : c * (5 * x ^ 4) ≤ c * (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) :=
    mul_le_mul_of_nonneg_left hS4.le hc
  rcases hc.eq_or_lt with hc0 | hcpos
  · rcases ha.eq_or_lt with ha0 | hapos
    · subst hc0; subst ha0
      nlinarith
    · have e1' : a * x ^ 2 * y ^ 2 * (3 * x ^ 2) <
          a * x ^ 2 * y ^ 2 * (x ^ 2 + x * y + y ^ 2) :=
        mul_lt_mul_of_pos_left hS2 (by positivity)
      nlinarith
  · have e2' : c * (5 * x ^ 4) < c * (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) :=
      mul_lt_mul_of_pos_left hS4 hcpos
    nlinarith

/-- Heating at and above `x₀` when `3 a x₀² + 5 c ≤ x₀⁴`. -/
theorem nextOrderTemp_strictAntiOn {a c x₀ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hx₀ : 0 < x₀)
    (h : 3 * a * x₀ ^ 2 + 5 * c ≤ x₀ ^ 4) :
    StrictAntiOn (nextOrderTemp a c) (Ici x₀) := by
  intro x hx y _ hxy
  have hx0 : 0 < x := lt_of_lt_of_le hx₀ hx
  have hxx : x₀ ≤ x := hx
  refine nextOrderTemp_lt_of_lt ha hc hx0 hxy ?_
  have h3a : 3 * a ≤ x₀ ^ 2 := by
    by_contra hcon
    push Not at hcon
    nlinarith [pow_pos hx₀ 2]
  have hsq : x₀ ^ 2 ≤ x ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hsq) (by nlinarith : (0 : ℝ) ≤ x ^ 2 + x₀ ^ 2 - 3 * a)]

/-- Cooling (temperature falling with the mass) on `(0, x₀]` when
`x₀⁴ ≤ 3 a x₀² + 5 c`. -/
theorem nextOrderTemp_strictMonoOn {a c x₀ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : x₀ ^ 4 ≤ 3 * a * x₀ ^ 2 + 5 * c) :
    StrictMonoOn (nextOrderTemp a c) (Ioc 0 x₀) := by
  intro x hx y hy hxy
  have hy0 : 0 < y := hx.1.trans hxy
  refine nextOrderTemp_lt_of_lt_below ha hc hx.1 hxy ?_
  have hyy : y ≤ x₀ := hy.2
  have hsq : y ^ 2 ≤ x₀ ^ 2 := by nlinarith
  -- y⁴ − 3a y² ≤ 5c: if y² ≤ 3a trivial, else monotone in y²
  by_cases hcase : y ^ 2 ≤ 3 * a
  · nlinarith [pow_pos hy0 2]
  · push Not at hcase
    nlinarith [mul_nonneg (sub_nonneg.2 hsq) (by nlinarith : (0 : ℝ) ≤ y ^ 2 + x₀ ^ 2 - 3 * a)]

/-- **The condition for cooling below the critical mass.** Within the
family, the temperature falls with the mass on the whole of `0 < x ≤ 2`
exactly when `16 ≤ 12 a + 5 c`. With `ε₁ = a/4` and `ε₂ = c/16` the relative
first- and next-order corrections at `x = 2`, this reads `1 ≤ 3 ε₁ + 5 ε₂`.
The range `0 < x ≤ 2` includes any `x` at which the member is negative;
`cooling_completion` locates its zero. -/
theorem cooling_below_critical_iff {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    StrictMonoOn (nextOrderTemp a c) (Ioc 0 2) ↔ 16 ≤ 12 * a + 5 * c := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    set d := 16 - 12 * a - 5 * c with hd
    have hdpos : 0 < d := by linarith
    have hd16 : d ≤ 16 := by linarith
    set q := 4 - d / 8 with hq
    have hq0 : 0 < q := by linarith
    have hq4 : q < 4 := by linarith
    have hsq : √q ^ 2 = q := Real.sq_sqrt hq0.le
    have hx0 : 0 < √q := Real.sqrt_pos.2 hq0
    have hx2 : √q < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    have hq4' : √q ^ 4 = q ^ 2 := by
      have : √q ^ 4 = (√q ^ 2) ^ 2 := by ring
      rw [this, hsq]
    have hturn : 3 * a * √q ^ 2 + 5 * c ≤ √q ^ 4 := by
      rw [hq4', hsq]
      nlinarith
    have hanti := nextOrderTemp_strictAntiOn ha hc hx0 hturn
    have h1 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hx2.le) hx2
    have h2 := h ⟨hx0, hx2.le⟩ ⟨by norm_num, le_rfl⟩ hx2
    exact lt_asymm h1 h2
  · intro h
    exact nextOrderTemp_strictMonoOn ha hc (by nlinarith)

/-- Within the family, heating on the whole of `x ≥ 2` holds exactly when
`12 a + 5 c ≤ 16`. -/
theorem heating_above_critical_family_iff {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    StrictAntiOn (nextOrderTemp a c) (Ici 2) ↔ 12 * a + 5 * c ≤ 16 := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    set d := 12 * a + 5 * c - 16 with hd
    have hdpos : 0 < d := by linarith
    -- a point q = x² > 4 that is still below the turning point
    obtain ⟨q, hq4, hqturn⟩ : ∃ q : ℝ, 4 < q ∧ q ^ 2 ≤ 3 * a * q + 5 * c := by
      have hm0 : 0 < min 1 (d / 9) := lt_min one_pos (by positivity)
      have hm1 : min 1 (d / 9) ≤ 1 := min_le_left _ _
      have hm2 : min 1 (d / 9) ≤ d / 9 := min_le_right _ _
      refine ⟨4 + min 1 (d / 9), by linarith, ?_⟩
      nlinarith
    have hq0 : 0 < q := by linarith
    have hsq : √q ^ 2 = q := Real.sq_sqrt hq0.le
    have hx2 : 2 < √q := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    have hq4' : √q ^ 4 = q ^ 2 := by
      have : √q ^ 4 = (√q ^ 2) ^ 2 := by ring
      rw [this, hsq]
    have hturn : √q ^ 4 ≤ 3 * a * √q ^ 2 + 5 * c := by
      rw [hq4', hsq]
      exact hqturn
    have h1 := h (mem_Ici.2 le_rfl) (mem_Ici.2 hx2.le) hx2
    have h2 := nextOrderTemp_lt_of_lt_below ha hc (by norm_num : (0 : ℝ) < 2) hx2 hturn
    exact lt_asymm h1 h2
  · intro h
    exact nextOrderTemp_strictAntiOn ha hc (by norm_num) (by nlinarith)

/-- The next-order coefficient that puts the maximum exactly at `x = 2`. -/
noncomputable def coolingCoefficient (a : ℝ) : ℝ := (16 - 12 * a) / 5

/-- **The cooling completion.** For `0 ≤ a < 4/3` the member with
`c = (16 − 12a)/5` heats on `x ≥ 2`, cools on `0 < x ≤ 2`, and reaches zero
temperature at a positive `x_e < 2`, staying positive above it. -/
theorem cooling_completion {a : ℝ} (ha : 0 ≤ a) (ha' : a < 4 / 3) :
    StrictAntiOn (nextOrderTemp a (coolingCoefficient a)) (Ici 2) ∧
    StrictMonoOn (nextOrderTemp a (coolingCoefficient a)) (Ioc 0 2) ∧
    ∃ xe : ℝ, 0 < xe ∧ xe < 2 ∧ nextOrderTemp a (coolingCoefficient a) xe = 0 ∧
      ∀ x, xe < x → 0 < nextOrderTemp a (coolingCoefficient a) x := by
  have hc : 0 < coolingCoefficient a := by unfold coolingCoefficient; linarith
  have hsum : 12 * a + 5 * coolingCoefficient a = 16 := by unfold coolingCoefficient; ring
  refine ⟨(heating_above_critical_family_iff ha hc.le).2 hsum.le,
    (cooling_below_critical_iff ha hc.le).2 hsum.ge, ?_⟩
  set c := coolingCoefficient a with hcdef
  have hdisc : 0 < a ^ 2 + 4 * c := by positivity
  set s := √(a ^ 2 + 4 * c) with hs
  have hs2 : s ^ 2 = a ^ 2 + 4 * c := Real.sq_sqrt hdisc.le
  have hspos : 0 < s := Real.sqrt_pos.2 hdisc
  have hsa : a < s := by
    rw [hs, Real.lt_sqrt ha]
    linarith
  have hs8 : s < 8 - a := by
    rw [hs, Real.sqrt_lt' (by linarith)]
    nlinarith
  set q := (a + s) / 2 with hq
  have hq0 : 0 < q := by positivity
  have hq4 : q < 4 := by rw [hq]; linarith
  have hqa : a < q := by rw [hq]; linarith
  have hqeq : q ^ 2 = a * q + c := by rw [hq]; nlinarith
  have hsq : √q ^ 2 = q := Real.sq_sqrt hq0.le
  have hxe0 : 0 < √q := Real.sqrt_pos.2 hq0
  refine ⟨√q, hxe0, ?_, ?_, ?_⟩
  · rw [Real.sqrt_lt' (by norm_num)]
    linarith
  · have hq4' : √q ^ 4 = q ^ 2 := by
      have : √q ^ 4 = (√q ^ 2) ^ 2 := by ring
      rw [this, hsq]
    unfold nextOrderTemp
    rw [hq4', hsq]
    have : 1 - a / q - c / q ^ 2 = 0 := by
      field_simp
      linarith
    rw [this, zero_div]
  · intro x hx
    have hx0 : 0 < x := hxe0.trans hx
    have hx2 : q < x ^ 2 := by
      have : √q ^ 2 < x ^ 2 := pow_lt_pow_left₀ hx hxe0.le (by norm_num)
      rwa [hsq] at this
    unfold nextOrderTemp
    apply div_pos _ hx0
    have hx4 : x ^ 4 = (x ^ 2) ^ 2 := by ring
    have : 1 - a / x ^ 2 - c / x ^ 4 = ((x ^ 2) ^ 2 - a * x ^ 2 - c) / x ^ 4 := by
      field_simp
    rw [this]
    apply div_pos _ (by positivity)
    nlinarith [mul_pos (sub_pos.2 hx2) (by linarith : (0 : ℝ) < x ^ 2 + q - a)]

/-- **The first-order coefficient does not fix the sign below `x = 2`.**
For `0 < a < 4/3`, two explicit laws share the Hawking term and the
first-order coefficient `a`:

* `inverseSeriesTemp a`, within `2a²/x⁵` of the first-order law, heating at
  every mass;
* `nextOrderTemp a (coolingCoefficient a)`, differing from the first-order
  law by exactly `coolingCoefficient a / x⁵`, heating on `x ≥ 2` and cooling
  on `[x_e, 2]` down to zero temperature at a positive `x_e < 2`.

The two remainders are not of the same size: the second is of order one,
not of order `a²` (`coolingCoefficient_gt`). The statement is that the
coefficient `a` alone leaves both behaviours open, not that both are
equally natural. -/
theorem first_order_data_underdetermine_sign {a : ℝ} (ha : 0 < a) (ha' : a < 4 / 3) :
    (∀ x, 0 < x → 0 ≤ inverseSeriesTemp a x - reducedTemp (a / 6) x ∧
      inverseSeriesTemp a x - reducedTemp (a / 6) x ≤ 2 * a ^ 2 / x ^ 5) ∧
    StrictAntiOn (inverseSeriesTemp a) (Ici 0) ∧
    (∀ x, 0 < x → reducedTemp (a / 6) x - nextOrderTemp a (coolingCoefficient a) x =
      coolingCoefficient a / x ^ 5) ∧
    StrictAntiOn (nextOrderTemp a (coolingCoefficient a)) (Ici 2) ∧
    ∃ xe : ℝ, 0 < xe ∧ xe < 2 ∧ nextOrderTemp a (coolingCoefficient a) xe = 0 ∧
      (∀ x, xe < x → 0 < nextOrderTemp a (coolingCoefficient a) x) ∧
      StrictMonoOn (nextOrderTemp a (coolingCoefficient a)) (Icc xe 2) := by
  obtain ⟨hanti, hmono, xe, hxe0, hxe2, hzero, hpos⟩ := cooling_completion ha.le ha'
  refine ⟨fun x hx => inverseSeriesTemp_sub_reducedTemp ha hx,
    inverseSeriesTemp_strictAntiOn ha,
    fun x hx => nextOrderTemp_sub_reducedTemp a (coolingCoefficient a) hx.ne',
    hanti, xe, hxe0, hxe2, hzero, hpos, ?_⟩
  exact hmono.mono (fun x hx => ⟨lt_of_lt_of_le hxe0 hx.1, hx.2⟩)

/-- The coefficient of the cooling member is not of next-order size: for
`0 ≤ a ≤ 7/30` (scalar through fermion content at `α = 1`) it exceeds
`48 a²`. -/
theorem coolingCoefficient_gt {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 7 / 30) :
    48 * a ^ 2 < coolingCoefficient a := by
  unfold coolingCoefficient
  nlinarith

/-- How large the next-order term must be at the critical mass for the
cooling completion: `c/16 = 1/5 − 3a/20`. For scalars (`a = 2/15`) that is
`9/50`, against a first-order term of `1/30`; for fermions (`a = 7/30`),
`33/200` against `7/120`. -/
theorem coolingCoefficient_values :
    coolingCoefficient (2 / 15) / 16 = 9 / 50 ∧ coolingCoefficient (7 / 30) / 16 = 33 / 200 := by
  unfold coolingCoefficient
  constructor <;> norm_num

/-! ## §6 — What forces a cooling phase -/

/-- **A zero-temperature state at positive mass forces a turnover.** Let
`T` be continuous on `[x_e, 2]`, vanish at `x_e < 2`, be positive at `2` and
strictly decreasing on `x ≥ 2`. Then `T` has a maximum over all `x ≥ x_e`
at some `x_* ∈ (x_e, 2]`, and it is not decreasing on `[x_e, 2]`: somewhere
between the zero-temperature state and the critical mass the hole cools as
it loses mass. The maximum may sit at `x = 2` itself. The existence of the
zero-temperature state is the assumption; nothing here supplies it. -/
theorem extremal_state_forces_turnover {T : ℝ → ℝ} {xe : ℝ} (hxe : xe < 2)
    (hcont : ContinuousOn T (Icc xe 2)) (h0 : T xe = 0) (hpos : 0 < T 2)
    (hanti : StrictAntiOn T (Ici 2)) :
    (∃ xs ∈ Ioc xe 2, ∀ x ∈ Ici xe, T x ≤ T xs) ∧ ¬ AntitoneOn T (Icc xe 2) := by
  constructor
  · obtain ⟨xs, hxs, hmax⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hxe.le) hcont
    have h2 : T 2 ≤ T xs := hmax ⟨hxe.le, le_rfl⟩
    have hne : xs ≠ xe := by
      rintro rfl
      linarith
    refine ⟨xs, ⟨lt_of_le_of_ne hxs.1 (Ne.symm hne), hxs.2⟩, ?_⟩
    intro x hx
    by_cases hx2 : x ≤ 2
    · exact hmax ⟨hx, hx2⟩
    · push Not at hx2
      have := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hx2.le) hx2
      linarith
  · intro h
    have := h ⟨le_rfl, hxe.le⟩ ⟨hxe.le, le_rfl⟩ hxe.le
    linarith

/-- **The turnover is not at the critical mass unless the slope vanishes
there.** If a law has a nonzero derivative at a point, that point is not a
local maximum. The first-order law has slope `(18ζ − 4)/16 ≠ 0` at `x = 2`
for `ζ ≠ 2/9`; a completion with the same slope at `x = 2` does not turn
over there. The cooling member of §5 turns over at `x = 2` only by changing
that slope by an amount of order one. -/
theorem not_isLocalMax_of_hasDerivAt_ne_zero {T : ℝ → ℝ} {x d : ℝ}
    (h : HasDerivAt T d x) (hd : d ≠ 0) : ¬ IsLocalMax T x :=
  fun hmax => hd (hmax.hasDerivAt_eq_zero h)

/-- The slope of the first-order law. -/
theorem reducedTemp_hasDerivAt (ζ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (reducedTemp ζ) ((18 * ζ - x ^ 2) / x ^ 4) x := by
  have hi := hasDerivAt_inv hx
  have h3 := (hi.pow 3).const_mul (6 * ζ)
  have h := hi.sub h3
  have heq : reducedTemp ζ = fun y : ℝ => y⁻¹ - 6 * ζ * y⁻¹ ^ 3 := by
    funext y
    unfold reducedTemp
    by_cases hy : y = 0
    · subst hy; simp
    · field_simp
  rw [heq]
  refine h.congr_deriv ?_
  have e : x⁻¹ ^ (3 - 1) = (x ^ 2)⁻¹ := by norm_num
  rw [e]
  push_cast
  field_simp
  ring

/-- The first-order law does not turn over at the critical mass unless
`ζ = 2/9`. -/
theorem reducedTemp_not_isLocalMax_at_critical {ζ : ℝ} (hζ : ζ ≠ 2 / 9) :
    ¬ IsLocalMax (reducedTemp ζ) 2 := by
  refine not_isLocalMax_of_hasDerivAt_ne_zero
    (reducedTemp_hasDerivAt ζ (by norm_num : (2 : ℝ) ≠ 0)) ?_
  intro h
  apply hζ
  have h' : 18 * ζ - (2 : ℝ) ^ 2 = 0 := by
    rcases div_eq_zero_iff.1 h with h | h
    · exact h
    · norm_num at h
  linarith

/-- Logarithmic slope at the critical mass, `x T′/T = (18ζ − 4)/(4 − 6ζ)`:
`−27/29` for scalars and `−99/113` for fermions, against `−1` for Hawking's law. -/
theorem log_slope_at_critical_values :
    (18 * (1 / 45 : ℝ) - 4) / (4 - 6 * (1 / 45)) = -27 / 29 ∧
    (18 * (7 / 180 : ℝ) - 4) / (4 - 6 * (7 / 180)) = -99 / 113 := by
  constructor <;> norm_num

/-! ## §7 — No kinematic obstruction: lapses with a given surface gravity

These lapses solve no field equation. With the root ratio `w` varying
along a family, the temperature below is not `dM/dS` of an area entropy.
The section shows only that the form of a static metric excludes none of
the laws above. -/

/-- A Reissner–Nordström-form lapse `f(r) = (1 − h/r)(1 − k/r)` with outer
root `h = s/(1+w)` and inner root `k = s w/(1+w)`, so that `h + k = s`.
`s` is the mass parameter (`s = 2 G M`), `w ∈ [0,1]` the ratio of the roots.
The second root stands for whatever stress supports the geometry; no field
equation is imposed. -/
noncomputable def rnLapse (s w r : ℝ) : ℝ :=
  (1 - s / ((1 + w) * r)) * (1 - s * w / ((1 + w) * r))

/-- The mass parameter: `f = 1 − s/r + O(1/r²)`. -/
theorem rnLapse_expand {s w r : ℝ} (hw : 0 ≤ w) (hr : r ≠ 0) :
    rnLapse s w r = 1 - s / r + s ^ 2 * w / ((1 + w) ^ 2 * r ^ 2) := by
  have h1 : (1 + w) ≠ 0 := by positivity
  unfold rnLapse
  field_simp
  ring

theorem rnLapse_horizon {s w : ℝ} (hs : 0 < s) (hw : 0 ≤ w) :
    rnLapse s w (s / (1 + w)) = 0 := by
  have h1 : (1 + w) ≠ 0 := by positivity
  unfold rnLapse
  have : s / ((1 + w) * (s / (1 + w))) = 1 := by field_simp
  rw [this]
  simp

/-- `s/(1+w)` is the outermost root: the lapse is positive outside it. -/
theorem rnLapse_pos {s w r : ℝ} (hs : 0 < s) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hr : s / (1 + w) < r) : 0 < rnLapse s w r := by
  have h1 : 0 < 1 + w := by positivity
  have hr0 : 0 < r := lt_trans (by positivity) hr
  have hsr : s < (1 + w) * r := by
    have := (div_lt_iff₀ h1).1 hr
    linarith
  unfold rnLapse
  apply mul_pos
  · rw [sub_pos, div_lt_one (by positivity)]
    exact hsr
  · rw [sub_pos, div_lt_one (by positivity)]
    nlinarith

/-- **Surface gravity.** `f′(h) = (1 − w²)/s`, so the Hawking temperature
`f′(h)/4π` is `(1 − w²)` times the Schwarzschild value `1/(4π s)`. -/
theorem rnLapse_hasDerivAt {s w : ℝ} (hs : 0 < s) (hw : 0 ≤ w) :
    HasDerivAt (rnLapse s w) ((1 - w ^ 2) / s) (s / (1 + w)) := by
  have h1 : (1 + w) ≠ 0 := by positivity
  have hs' : s ≠ 0 := hs.ne'
  have hh : s / (1 + w) ≠ 0 := by positivity
  have hi := hasDerivAt_inv hh
  have hA := (hi.const_mul s).const_sub 1
  have hB := (hi.pow 2).const_mul (s ^ 2 * w / (1 + w) ^ 2)
  have h := hA.add hB
  have heq : rnLapse s w =
      fun r : ℝ => 1 - s * r⁻¹ + s ^ 2 * w / (1 + w) ^ 2 * r⁻¹ ^ 2 := by
    funext r
    by_cases hr : r = 0
    · subst hr; unfold rnLapse; simp
    · rw [rnLapse_expand hw hr]
      field_simp
  rw [heq]
  refine h.congr_deriv ?_
  have e : (s / (1 + w))⁻¹ ^ (2 - 1) = (1 + w) / s := by
    norm_num
  rw [e]
  push_cast
  field_simp
  ring

/-- **Every law not exceeding Hawking's is a surface-gravity temperature.**
For a mass parameter `x > 0` and a reduced temperature `0 ≤ τ ≤ 1/x`, the
lapse with `w = √(1 − τ x)` has mass parameter `x`, outermost root
`x/(1+w)`, and `f′ = τ` there. At `τ = 0` it is the extremal lapse `w = 1`. -/
theorem lapse_realizes {x τ : ℝ} (hx : 0 < x) (hτ0 : 0 ≤ τ) (hτ1 : τ * x ≤ 1) :
    HasDerivAt (rnLapse x √(1 - τ * x)) τ (x / (1 + √(1 - τ * x))) ∧
    rnLapse x √(1 - τ * x) (x / (1 + √(1 - τ * x))) = 0 ∧
    ∀ r, x / (1 + √(1 - τ * x)) < r → 0 < rnLapse x √(1 - τ * x) r := by
  have hw0 : 0 ≤ √(1 - τ * x) := Real.sqrt_nonneg _
  have hw1 : √(1 - τ * x) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show 1 - τ * x ≤ 1 by nlinarith [mul_nonneg hτ0 hx.le])
  have hsq : √(1 - τ * x) ^ 2 = 1 - τ * x := Real.sq_sqrt (by linarith)
  refine ⟨?_, rnLapse_horizon hx hw0, fun r hr => rnLapse_pos hx hw0 hw1 hr⟩
  have h := rnLapse_hasDerivAt hx hw0
  rw [hsq] at h
  refine h.congr_deriv ?_
  field_simp
  ring

/-- The inverse-series (always heating) law is matched by static lapses at
every mass. -/
theorem inverseSeriesTemp_realized {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    ∃ w h : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ rnLapse x w h = 0 ∧ (∀ r, h < r → 0 < rnLapse x w r) ∧
      HasDerivAt (rnLapse x w) (inverseSeriesTemp a x) h := by
  have hτ0 := (inverseSeriesTemp_pos ha hx.le).le
  have hτ1 : inverseSeriesTemp a x * x ≤ 1 := by
    have := (le_div_iff₀ hx).1 (inverseSeriesTemp_le_hawking ha hx)
    linarith
  obtain ⟨hd, hz, hp⟩ := lapse_realizes hx hτ0 hτ1
  refine ⟨_, _, Real.sqrt_nonneg _, ?_, hz, hp, hd⟩
  simpa using Real.sqrt_le_sqrt
    (show 1 - inverseSeriesTemp a x * x ≤ 1 by nlinarith [mul_nonneg hτ0 hx.le])

/-- Every member of the next-order family is matched by static lapses
wherever its temperature is nonnegative; at a zero of the temperature the
lapse is extremal. -/
theorem nextOrderTemp_realized {a c x : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hx : 0 < x)
    (hT : 0 ≤ nextOrderTemp a c x) :
    ∃ w h : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ rnLapse x w h = 0 ∧ (∀ r, h < r → 0 < rnLapse x w r) ∧
      HasDerivAt (rnLapse x w) (nextOrderTemp a c x) h ∧
      (nextOrderTemp a c x = 0 → w = 1) := by
  have hτ1 : nextOrderTemp a c x * x ≤ 1 := by
    have h1 : nextOrderTemp a c x * x = 1 - a / x ^ 2 - c / x ^ 4 := by
      unfold nextOrderTemp
      field_simp
    have h2 : 0 ≤ a / x ^ 2 := by positivity
    have h3 : 0 ≤ c / x ^ 4 := by positivity
    linarith
  obtain ⟨hd, hz, hp⟩ := lapse_realizes hx hT hτ1
  refine ⟨_, _, Real.sqrt_nonneg _, ?_, hz, hp, hd, ?_⟩
  · simpa using Real.sqrt_le_sqrt
      (show 1 - nextOrderTemp a c x * x ≤ 1 by nlinarith [mul_nonneg hT hx.le])
  · intro h0
    rw [h0]
    simp

end SKEFTHawking.EvaporationTurnoverNoGo
