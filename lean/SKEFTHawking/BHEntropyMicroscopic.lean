import SKEFTHawking.Basic
import SKEFTHawking.LinearizedEFE
import SKEFTHawking.LaplaceMethod
import SKEFTHawking.LaplaceMethodAsymptotic
import SKEFTHawking.ContinuumCatalan
import SKEFTHawking.RibbonCategory
import SKEFTHawking.FibonacciMTC
import SKEFTHawking.ModularInvarianceConstraint
import Mathlib

/-!
# Bekenstein-Hawking Entropy from MTC State Counting

## Overview

Phase 6a Wave 3. Formalizes the Bekenstein-Hawking entropy
`S = A/(4 G_N) − (3/2) log(A/(4 G_N)) + c_0` for a horizon S²
carrying simple-object labels of a Modular Tensor Category (MTC),
following Kaul–Majumdar (PRL 84, 5255 (2000), arXiv:gr-qc/0002040).

**Scoping mode (per deep-research return).** This module ships in
**Outcome-3 (tracked-hypothesis) mode** for the general MTC case, with
an **Outcome-2 (Conditional) sub-corollary** specialized to SU(2)_k
under the Kaul–Majumdar derivation. Per the Wave 3 deep-research
return (`Lit-Search/Phase-6a/6a-Horizon MTC boundary conditions for
Bekenstein-Hawking entropy- a literature survey for Wave 3.md`,
2026-04-25):

1. **No published derivation pins a specific MTC at a 4D BH horizon
   in an ADW / tetrad-condensate substrate.** The 4D ADW + MTC + horizon
   synthesis is novel research-level work as of April 2026 and is
   flagged as such throughout this module.
2. **The Kaul–Majumdar SU(2)_k Verlinde-formula route is the only
   equation-level closed form** yielding the −3/2 log coefficient
   (½ Gaussian saddle + 1 SU(2)-singlet projection from the
   `I₀ − I₁` cancellation).
3. **The leading 1/4 prefactor is a TUNING (Immirzi γ), not a
   derivation.** Encoded as the `γ_immirzi` field of `HorizonMTCBC`.
4. **The logarithm depends on the theory.** For a 4D Schwarzschild black hole of radius `a`, Sen
   (arXiv:1205.0971) finds `+(212/45 − 3) ln a` from the heat kernel of pure gravity, per unit of
   mass. In this variable and ensemble the loop-gravity count gives `−2 ln a`
   (`loopGravityLogCoeffPerMass`). The two differ by `167/45`.

## Novelty Flags

1. **NOVEL:** Kaul–Majumdar Verlinde counting applied to a non-LQG,
   ADW / tetrad-condensate substrate.
2. **NOVEL:** Identification of any specific finite MTC (Fib, Ising,
   D(S₃)) as the horizon BC in 4D non-extremal BHs.
3. **NOVEL:** Walker–Wang anomaly-inflow matching between a Z₂-time-
   reversal-symmetric ADW bulk and a 3D boundary SET on the horizon.
4. **STANDARD:** The Kaul–Majumdar SU(2)_k −3/2 result itself, the
   Verlinde formula, MTC quantum-dimension identities.

## References

- Kaul & Majumdar, PRL 84, 5255 (2000), arXiv:gr-qc/0002040 — primary.
- Kaul, SIGMA 8, 005 (2012), arXiv:1201.6102 — comprehensive review.
- Domagala & Lewandowski, CQG 21, 5233 (2004), arXiv:gr-qc/0407051 — γ_DL.
- Meissner, CQG 21, 5245 (2004), arXiv:gr-qc/0407052 — the same count, `γ = 0.2375`.
- Mitra, arXiv:1406.5524 — the count of `2j+1` states, `γ = 0.2741`.
- Engle-Noui-Perez, PRL 105, 031302 (2010), arXiv:0905.3168.
- Carlip, CQG 17, 4175 (2000), arXiv:gr-qc/0005017 — Cardy-CFT route.
- Sen, JHEP 04, 156 (2013), arXiv:1205.0971 — heat-kernel disagreement.
- Solodukhin, Living Rev. Rel. 14, 8 (2011), arXiv:1104.3712.
- Walker & Wang, Front. Phys. 7, 150 (2012), arXiv:1104.2632 — anomaly inflow.
- Bombelli, Koul, Lee, Sorkin, PRD 34, 373 (1986).
- Jacobson, arXiv:gr-qc/9404039 — induced gravity.
- Kitaev, Ann. Phys. 321, 2 (2006), arXiv:cond-mat/0506438.
- McGough & Verlinde, JHEP 11, 208 (2013), arXiv:1308.2342 — closest published precedent.
- Phase 6a Wave 3 deep-research return.
- LinearizedEFE.lean (Phase 6a Wave 1) — `G_N_emerg` Sakharov closed form.

-/

namespace SKEFTHawking.BHEntropyMicroscopic

open Real Filter Topology

/-! ## §1 — Kaul–Majumdar closed-form Bekenstein-Hawking entropy -/

/--
**Kaul–Majumdar closed-form Bekenstein-Hawking entropy.**

`S(A) = A/(4 G_N) − (3/2) log(A/(4 G_N)) + c_0`.

The leading `A/(4 G_N)` is fixed by the Immirzi γ tuning (NOT a
derivation; see deep-research §3). The `−(3/2)` log coefficient
IS a derivation: ½ from the Gaussian saddle + 1 from the SU(2)-singlet
projection (`I₀ − I₁` cancellation, Kaul–Majumdar Eq. (15)).
-/
noncomputable def kaulMajumdarS (A G_N c0 : ℝ) : ℝ :=
  A / (4 * G_N) - (3 / 2) * Real.log (A / (4 * G_N)) + c0

/-- Reduced area `A/(4 G_N)`, used throughout the saddle-point analysis. -/
noncomputable def reducedArea (A G_N : ℝ) : ℝ := A / (4 * G_N)

/--
**Structural extraction of the Kaul–Majumdar log coefficient.**

`kaulMajumdarS - leading - constant = (-3/2) · log(reducedArea)`.

This is the substantive "log coefficient is exactly −3/2" statement:
isolating the log-correction term as `S − [linear part] − [constant]`
yields exactly `−3/2 · log` of the reduced area, with no other
A-dependent contributions. Falsifies the toy possibility that c_log
could differ from −3/2 within the Kaul-Majumdar derivation tree.
-/
theorem kaul_majumdar_log_coefficient (A G_N c0 : ℝ) :
    kaulMajumdarS A G_N c0 - reducedArea A G_N - c0
      = (-3 / 2) * Real.log (reducedArea A G_N) := by
  unfold kaulMajumdarS reducedArea
  ring

/--
**Kaul–Majumdar log-coefficient decomposition.**

`c_log = c_Gaussian + c_singlet = −1/2 + (−1) = −3/2`.

The −1/2 comes from the standard Laplace-method asymptotic
`I₀ ~ C exp(F(0))/√(−F''(0))` (Watson's lemma); the −1 comes from
the `I₀ − I₁` cancellation in Kaul–Majumdar Eq. (12)–(15) that
produces an extra inverse-Hessian factor `1/(−F''(0))`.
-/
theorem kaul_majumdar_log_decomposition :
    (-(1 : ℝ) / 2) + (-1 : ℝ) = -3 / 2 := by ring

/-- Sen's coefficient of `ln a` in the entropy of a 4D Schwarzschild black hole of radius `a`, for
pure gravity (arXiv:1205.0971, Eq. (1.5)). It counts the singlet states per unit of mass. -/
noncomputable def senFourDimSchwarzschildLogCoeff : ℝ := (212 : ℝ) / 45 - 3

/-- The coefficient of `ln a` per unit of mass that follows from a coefficient `c` of `ln A` per
unit of area. With `A ∝ a²` the logarithm gives `2c`. The mass is proportional to `a`, so
`dA/dM ∝ a` adds `1` (arXiv:1205.0971, Eqs. (4.1) to (4.3)). -/
def logCoeffPerMass (c : ℝ) : ℝ := 2 * c + 1

/-- The change of variables behind `logCoeffPerMass`: a density of states `A^c` per unit of area,
with `A = κa²` and `a = βM`, is a density proportional to `a^(2c+1)` per unit of mass. -/
theorem density_per_mass {c κ β M : ℝ} (hκ : 0 < κ) (hβ : 0 < β) (hM : 0 < M) :
    (κ * (β * M) ^ 2) ^ c * deriv (fun m => κ * (β * m) ^ 2) M =
      (2 * κ ^ (c + 1) * β) * (β * M) ^ logCoeffPerMass c := by
  have ha : 0 < β * M := mul_pos hβ hM
  have hd : deriv (fun m => κ * (β * m) ^ 2) M = 2 * κ * β * (β * M) := by
    have h : HasDerivAt (fun m => κ * (β * m) ^ 2) (κ * (2 * (β * M) ^ 1 * (β * 1))) M :=
      ((((hasDerivAt_id M).const_mul β).pow 2).const_mul κ)
    rw [h.deriv]
    ring
  rw [hd, Real.mul_rpow hκ.le (by positivity), ← Real.rpow_natCast (β * M) 2, ← Real.rpow_mul ha.le,
    logCoeffPerMass, Real.rpow_add hκ, Real.rpow_one, Real.rpow_add ha, Real.rpow_one]
  push_cast
  ring

/-- The loop-gravity coefficient in Sen's variable, from the `−3/2` of the Kaul–Majumdar entropy.
`kaulMajumdar_density_per_mass` derives it from `kaulMajumdarS`. -/
noncomputable def loopGravityLogCoeffPerMass : ℝ := logCoeffPerMass (-3 / 2)

theorem loopGravityLogCoeffPerMass_eq : loopGravityLogCoeffPerMass = -2 := by
  norm_num [loopGravityLogCoeffPerMass, logCoeffPerMass]

/-- **The loop-gravity density of states per unit of mass.** Take the Kaul–Majumdar entropy for the
area `A = κa²` with `a = βM`. The density `exp S(A) dA/dM` is `exp(A/(4G))` times
`a ^ loopGravityLogCoeffPerMass`, up to a constant. -/
theorem kaulMajumdar_density_per_mass {G_N c0 κ β M : ℝ} (hG : 0 < G_N) (hκ : 0 < κ) (hβ : 0 < β)
    (hM : 0 < M) :
    Real.exp (kaulMajumdarS (κ * (β * M) ^ 2) G_N c0) * deriv (fun m => κ * (β * m) ^ 2) M =
      (Real.exp c0 * (4 * G_N) ^ (3 / 2 : ℝ) * (2 * κ ^ (-3 / 2 + 1 : ℝ) * β)) *
        (Real.exp (κ * (β * M) ^ 2 / (4 * G_N)) * (β * M) ^ loopGravityLogCoeffPerMass) := by
  have hA : 0 < κ * (β * M) ^ 2 := by positivity
  have hS : Real.exp (kaulMajumdarS (κ * (β * M) ^ 2) G_N c0) =
      Real.exp (κ * (β * M) ^ 2 / (4 * G_N)) * Real.exp c0 * (4 * G_N) ^ (3 / 2 : ℝ) *
        (κ * (β * M) ^ 2) ^ (-3 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos hA, Real.rpow_def_of_pos (by positivity : 0 < 4 * G_N),
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, kaulMajumdarS,
      Real.log_div hA.ne' (by positivity)]
    congr 1
    ring
  rw [hS, mul_assoc, density_per_mass hκ hβ hM, loopGravityLogCoeffPerMass]
  ring

/-- The heat-kernel and the loop-gravity logarithms differ, in the same variable and ensemble. -/
theorem sen_4d_disagrees_with_kaul_majumdar :
    senFourDimSchwarzschildLogCoeff ≠ loopGravityLogCoeffPerMass := by
  rw [loopGravityLogCoeffPerMass_eq, senFourDimSchwarzschildLogCoeff]
  norm_num

/-- Sen's coefficient is positive. The loop-gravity one is negative. -/
theorem sen_4d_log_coeff_pos : 0 < senFourDimSchwarzschildLogCoeff := by
  unfold senFourDimSchwarzschildLogCoeff
  norm_num

/-- The difference of the two coefficients of `ln a` is `167/45`. -/
theorem sen_4d_gap :
    senFourDimSchwarzschildLogCoeff - loopGravityLogCoeffPerMass = 167 / 45 := by
  rw [loopGravityLogCoeffPerMass_eq, senFourDimSchwarzschildLogCoeff]
  norm_num

/-- The difference is larger than 3. -/
theorem sen_4d_quantitative_disagreement_bound :
    3 < senFourDimSchwarzschildLogCoeff - loopGravityLogCoeffPerMass := by
  rw [sen_4d_gap]
  norm_num

/-! ## §2 — Laplace-saddle limit of the Verlinde-counted entropy
                  (Wave 6a.7 — axiom retired) -/

/-- **Puncture-number variable** `x(A) = A / (8 G_N log 2) = reducedArea / (2 log 2)`: the
SU(2) singlet-count argument whose leading log-dimension `2·x·log 2` equals the reduced area
`A/(4 G_N)`. -/
noncomputable def verlindeArea (A G_N : ℝ) : ℝ := A / (8 * G_N * Real.log 2)

/-- **Kaul–Majumdar additive constant** the faithful continuum entropy converges to:
`(3/2)·log(2 log 2) − ½·log π` — the change-of-variables constant `(3/2)·log(2 log 2)`
(from `x = reducedArea/(2 log 2)`) plus the Catalan principal-part constant `−½·log π`. -/
noncomputable def kmConstant : ℝ :=
  (3 / 2) * Real.log (2 * Real.log 2) - (1 / 2) * Real.log Real.pi

/--
**Faithful Verlinde-counted SU(2)_k horizon entropy (Wave 7C — substrate-audit #13 CLOSED).**

`verlindeEntropy_SU2k A G_N := continuumLogCatalan (x(A))` — the LITERAL log of the
Γ-interpolated SU(2) singlet dimension `Γ(2x+1)/(Γ(x+1)·Γ(x+2))` evaluated at the puncture
variable `x(A) = A/(8 G_N log 2)`.

This is a genuine, independent analytic object (the analytic continuation of the Catalan singlet
count), **not** the saddle self-definition `:= kaulMajumdarS A G_N 0` that Wave 6a.7 shipped
(substrate-audit finding #13, "defining-the-conclusion"). The Kaul–Majumdar closed form
`kaulMajumdarS` is now a *derived corollary* — `gaussianSaddleAsymptotic` is the genuine `O(1/A)`
rate, no longer the vacuous `|x − x| = 0`. The `−3/2` log coefficient is carried by
`ContinuumCatalan.continuumLogCatalan_isBigO` (kernel-pure), ultimately from the `Real.Gamma`
Stirling-with-remainder `GammaStirling.logGamma_sub_stirlingPart_isBigO`. The discrete `O(1/m)`
analogue is `LaplaceMethodAsymptotic.log_singletCount_sub_rate`.
-/
noncomputable def verlindeEntropy_SU2k (A G_N : ℝ) : ℝ :=
  ContinuumCatalan.continuumLogCatalan (verlindeArea A G_N)

/-- **Change of variables: the Kaul–Majumdar saddle IS the continuum principal part.** For
`A, G_N > 0`, `kaulMajumdarS A G_N kmConstant = 2·x(A)·log 2 − (3/2)·log x(A) − ½·log π`
*exactly* (`2·x·log 2 = A/(4 G_N)` cancels the `log 2`; the `−(3/2)·log(2 log 2)` from
`x = reducedArea/(2 log 2)` folds into `kmConstant`). -/
theorem kaulMajumdarS_eq_continuum_principal (A G_N : ℝ) (hA : 0 < A) (hG : 0 < G_N) :
    kaulMajumdarS A G_N kmConstant
      = 2 * verlindeArea A G_N * Real.log 2 - (3 / 2) * Real.log (verlindeArea A G_N)
        - (1 / 2) * Real.log Real.pi := by
  have h2log2 : (0 : ℝ) < 2 * Real.log 2 := by positivity
  have hra : (0 : ℝ) < A / (4 * G_N) := by positivity
  have hva : verlindeArea A G_N = A / (4 * G_N) / (2 * Real.log 2) := by
    unfold verlindeArea; field_simp; ring
  have hlogva : Real.log (verlindeArea A G_N)
      = Real.log (A / (4 * G_N)) - Real.log (2 * Real.log 2) := by
    rw [hva, Real.log_div (ne_of_gt hra) (ne_of_gt h2log2)]
  have hlead : 2 * verlindeArea A G_N * Real.log 2 = A / (4 * G_N) := by
    unfold verlindeArea; field_simp; ring
  unfold kaulMajumdarS kmConstant
  rw [hlead, hlogva]; ring

/--
**Gaussian-saddle asymptotic (Wave 7C — genuine `O(1/A)` rate).**

For each `G_N > 0`, the *faithful* continuum Verlinde entropy `verlindeEntropy_SU2k` converges to
the Kaul–Majumdar closed form `kaulMajumdarS A G_N kmConstant` at rate `O(1/A)` as `A → ∞`.

This replaces the Wave-6a.7 vacuity: there `verlindeEntropy_SU2k := kaulMajumdarS A G_N 0`, so the
bound was the trivial `|x − x| = 0 ≤ C/A` (substrate-audit #13). Now `verlindeEntropy_SU2k` is the
literal Γ-Catalan log-dimension and this is the genuine saddle-point statement, derived from
`ContinuumCatalan.continuumLogCatalan_isBigO` (kernel-pure, via the `Real.Gamma`
Stirling-with-remainder). The additive constant is `kmConstant ≠ 0` — the literal Verlinde sum's
genuine constant — not the prior `c₀ = 0`; and the rate constant depends on `G_N` (the puncture
variable scales as `A/(8 G_N log 2)`), so the statement is per-`G_N` rather than uniform.
-/
theorem gaussianSaddleAsymptotic (G_N : ℝ) (hG : 0 < G_N) :
    (fun A : ℝ => verlindeEntropy_SU2k A G_N - kaulMajumdarS A G_N kmConstant)
      =O[Filter.atTop] (fun A : ℝ => 1 / A) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hc : (0 : ℝ) < 8 * G_N * Real.log 2 := by positivity
  -- x(A) → ∞
  have hva_tendsto : Filter.Tendsto (fun A : ℝ => verlindeArea A G_N) Filter.atTop Filter.atTop := by
    have hfun : (fun A : ℝ => verlindeArea A G_N) = (fun A : ℝ => (8 * G_N * Real.log 2)⁻¹ * A) := by
      funext A; unfold verlindeArea; rw [div_eq_inv_mul]
    rw [hfun]
    exact Filter.tendsto_id.const_mul_atTop (inv_pos.mpr hc)
  -- 1/x(A) = O(1/A) (it is a positive constant multiple of 1/A)
  have hva_bigO : (fun A : ℝ => 1 / verlindeArea A G_N) =O[Filter.atTop] (fun A : ℝ => 1 / A) := by
    have hfun : (fun A : ℝ => 1 / verlindeArea A G_N)
        = (fun A : ℝ => (8 * G_N * Real.log 2) * (1 / A)) := by
      funext A; unfold verlindeArea; rw [one_div_div]; ring
    rw [hfun]
    exact (Asymptotics.isBigO_refl (fun A : ℝ => 1 / A) Filter.atTop).const_mul_left _
  -- compose the continuum asymptotic with x(A), then match the target pointwise
  have hcomp := (ContinuumCatalan.continuumLogCatalan_isBigO.comp_tendsto hva_tendsto).trans hva_bigO
  refine hcomp.congr' ?_ (Filter.EventuallyEq.refl _ _)
  filter_upwards [Filter.eventually_gt_atTop 0] with A hA
  simp only [Function.comp_apply]
  unfold verlindeEntropy_SU2k
  rw [kaulMajumdarS_eq_continuum_principal A G_N hA hG]

/-- **Public face of the saddle-point bound** (re-export of `gaussianSaddleAsymptotic`). -/
theorem kaulMajumdar_asymptotic_within_OoneOverA (G_N : ℝ) (hG : 0 < G_N) :
    (fun A : ℝ => verlindeEntropy_SU2k A G_N - kaulMajumdarS A G_N kmConstant)
      =O[Filter.atTop] (fun A : ℝ => 1 / A) :=
  gaussianSaddleAsymptotic G_N hG

/--
**Verlinde → Kaul–Majumdar large-area convergence.** The faithful continuum entropy converges to
the Kaul–Majumdar closed form (with the genuine constant `kmConstant`) as `A → ∞`. Derived from
the `O(1/A)` rate `gaussianSaddleAsymptotic` and `1/A → 0`.
-/
theorem verlinde_matches_kaul_majumdar_at_large_area (G_N : ℝ) (hG : 0 < G_N) :
    Filter.Tendsto (fun A : ℝ => verlindeEntropy_SU2k A G_N - kaulMajumdarS A G_N kmConstant)
      Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun A : ℝ => 1 / A) Filter.atTop (nhds 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  exact (gaussianSaddleAsymptotic G_N hG).trans_tendsto h0

/--
**Literal Verlinde-sum derivation at the `O(1/A)` rate (Wave 7C — DISCHARGED, audit-#13 closed).**

The faithful continuum Verlinde entropy minus its Kaul–Majumdar saddle is `O(1/A)` for every
`G_N > 0`. This is the strictly-stronger `≤ C/A` *rate* that Wave 7B left as future work (Wave 7B
had only the discrete `O(1)`; Wave 7C now has the discrete `O(1/m)` rate
`LaplaceMethodAsymptotic.log_singletCount_sub_rate` AND this continuum `O(1/A)` form). Discharged
by `gaussianSaddleAsymptotic`, ultimately from the `Real.Gamma` Stirling-with-remainder
(`GammaStirling.logGamma_sub_stirlingPart_isBigO`) + the continuum Catalan asymptotic
(`ContinuumCatalan.continuumLogCatalan_isBigO`), all kernel-pure. The earlier `≤ C/A`-against-`c₀=0`
self-definition vacuity (`|x − x| = 0`) is now fully eliminated: the entropy is the literal
Γ-Catalan log-dimension and the saddle is its genuine asymptotic limit.
-/
def H_VerlindeKMLiteralSumDerivation : Prop :=
  ∀ G_N : ℝ, 0 < G_N →
    (fun A : ℝ => verlindeEntropy_SU2k A G_N - kaulMajumdarS A G_N kmConstant)
      =O[Filter.atTop] (fun A : ℝ => 1 / A)

/-- **Discharge of `H_VerlindeKMLiteralSumDerivation`** (Wave 7C, kernel-pure): the faithful
continuum entropy meets the strong `O(1/A)` rate against its genuine Kaul–Majumdar saddle. -/
theorem H_VerlindeKMLiteralSumDerivation_discharged : H_VerlindeKMLiteralSumDerivation :=
  fun G_N hG => gaussianSaddleAsymptotic G_N hG

/-! ## §3 — Per-MTC abstract data carrier -/

/--
**Abstract horizon-MTC data.** A finite label set indexing simple
objects, per-object positive quantum dimensions, a unit object with
`d = 1`, an attainable maximum `d_max`, per-object area contributions,
a dominant simple object, and the Immirzi tuning parameter γ.

The MTC-categorical structure (S, T modular matrices; F, R braided
data) is NOT formalized at this abstract level. Concrete instances
live in `SU2kFusion`, `FibonacciMTC`, `IsingBraiding`, `S3CenterAnyons`.
-/
structure HorizonMTCBC where
  num_objects : ℕ
  num_pos : 0 < num_objects
  quantum_dim : Fin num_objects → ℝ
  quantum_dim_pos : ∀ a, 0 < quantum_dim a
  unit_obj : Fin num_objects
  quantum_dim_unit : quantum_dim unit_obj = 1
  d_max : ℝ
  d_max_attained : ∃ a, quantum_dim a = d_max
  d_max_upper : ∀ a, quantum_dim a ≤ d_max
  dominant_obj : Fin num_objects
  γ_immirzi : ℝ
  γ_pos : 0 < γ_immirzi

namespace HorizonMTCBC

/-- The unit object's quantum dimension is bounded above by `d_max`. -/
theorem one_le_d_max (H : HorizonMTCBC) : 1 ≤ H.d_max := by
  have := H.d_max_upper H.unit_obj
  rw [H.quantum_dim_unit] at this
  exact this

/-- `d_max > 0`: positive quantum dimensions. -/
theorem d_max_pos (H : HorizonMTCBC) : 0 < H.d_max :=
  lt_of_lt_of_le zero_lt_one H.one_le_d_max

/-- `log d_max ≥ 0` (since `d_max ≥ 1`). The structural F2 anchor. -/
theorem log_d_max_nonneg (H : HorizonMTCBC) : 0 ≤ Real.log H.d_max :=
  Real.log_nonneg H.one_le_d_max

/-- Total quantum dimension squared `D² = Σ_a d_a²`. -/
noncomputable def globalDimSq (H : HorizonMTCBC) : ℝ :=
  ∑ a : Fin H.num_objects, (H.quantum_dim a) ^ 2

/-- `D² > 0`: contains at least the unit's `1² = 1`. -/
theorem globalDimSq_pos (H : HorizonMTCBC) : 0 < H.globalDimSq := by
  unfold globalDimSq
  apply Finset.sum_pos' (fun a _ => sq_nonneg _)
  exact ⟨H.unit_obj, Finset.mem_univ _, by
    rw [H.quantum_dim_unit]; norm_num⟩

/--
**Area-law leading coefficient ansatz** (Kitaev cond-mat/0506438):
`κ_C = c · log d_max` for some O(1) prefactor `c`.

Wave 3 uses `c = 1` as a normalization choice; the physical content is
that κ_C vanishes precisely when log d_max = 0 (abelian MTC). Falsifier
F2 of `H_HorizonBoundaryCondition` triggers when κ_C ≤ 0.
-/
noncomputable def areaLawKappa (H : HorizonMTCBC) : ℝ := Real.log H.d_max

/-- κ_C ≥ 0 always. -/
theorem areaLawKappa_nonneg (H : HorizonMTCBC) : 0 ≤ H.areaLawKappa :=
  H.log_d_max_nonneg

end HorizonMTCBC

/-! ## §3.7 — Modular data of the horizon and the anomaly requirement

`modularInvariant` is a field of `H_HorizonBoundaryCondition` (§4). `anomalyMatch` is a separate
requirement. -/

/--
**Horizon modular + anomaly data.** Companion carrier to `HorizonMTCBC`, holding
the S-matrix-bearing modular data (`PreModularData`) and the chiral central charge
`c₋`. Kept *separate* from `HorizonMTCBC` (which has external consumers —
`QECHolographyBridge`, `HolographicCFunctionMTC`) so enriching the boundary
condition with modular structure does not ripple into those modules' carrier.
-/
structure HorizonModularData where
  md : SKEFTHawking.PreModularData ℝ
  c_minus : ℝ

/--
**Mod-8 perturbative-gravitational-anomaly predicate (Walker–Wang Z₂ inflow).**
The chiral central charge has a vanishing perturbative gravitational anomaly mod 8,
`8 ∣ c₋` — exactly the mod-8 factor of the `24 = 8 × 3` framing-anomaly
decomposition in `ModularInvarianceConstraint` (`twenty_four_decomposition`).

**Honesty note (what this is and is NOT).** This is the *trivial-anomaly-mod-8*
condition; it is NOT a biconditional for "bounds a Z₂-symmetric Walker–Wang bulk".
The canonical Z₂ Walker–Wang example — the 3-fermion (3F) model — bounds such a
bulk yet realizes the *nontrivial* `c₋ ≡ 4 (mod 8)` class, so `8 ∣ c₋` is strictly
the vanishing-anomaly condition, not WW-bulk-bounding. The ADW substrate's
`c₋ = 8 N_f` (`WangBridge`) satisfies `8 ∣ c₋` by construction; a chiral MTC
(`c₋ ∉ 8ℤ`, e.g. Fibonacci `14/5`, Ising `1/2`) does not.
-/
def chiralAnomalyVanishesMod8 (c_minus : ℝ) : Prop := ∃ k : ℤ, c_minus = 8 * (k : ℝ)

namespace HorizonModularData

/-- **Modular-invariance condition**: the S-matrix is non-degenerate (`det S ≠ 0`). -/
def modularInvariant (M : HorizonModularData) : Prop := M.md.modular

/-- **Anomaly requirement**: `8 ∣ c₋`, see `chiralAnomalyVanishesMod8`. -/
def anomalyMatch (M : HorizonModularData) : Prop := chiralAnomalyVanishesMod8 M.c_minus

end HorizonModularData

/-- **`modularInvariant` witness.** The Fibonacci modular data is non-degenerate
(`FibonacciMTC.fib_modular`), so a Fibonacci-carrying horizon datum satisfies the
real modular-invariance condition — non-vacuously (a premodular *non*-modular
category with degenerate `S` fails it). -/
theorem fibonacci_satisfies_modularInvariant :
    (HorizonModularData.mk FibonacciMTC.fibData (14 / 5)).modularInvariant :=
  FibonacciMTC.fib_modular

/-- A degenerate-`S` premodular datum (`S = !![1,1;1,1]`, so `det S = 0`). -/
noncomputable def degenerateSData : SKEFTHawking.PreModularData ℝ where
  n := 2
  hn := by norm_num
  S := !![1, 1; 1, 1]
  d := ![1, 1]
  N := fun _ _ _ => 0

/-- **`modularInvariant` falsifier.** A premodular datum with a degenerate `S`-matrix
(`det S = 0`) fails `modularInvariant` — the symmetric counterpart to the two
`anomalyMatch` falsifiers, so the Wave-8 modular condition is non-vacuous in both
directions (a real witness `fibonacci_satisfies_modularInvariant` AND a real
falsifier). -/
theorem degenerate_S_violates_modularInvariant :
    ¬ (HorizonModularData.mk degenerateSData 0).modularInvariant := by
  have hdet : degenerateSData.S.det = 0 := by
    unfold degenerateSData; simp [Matrix.det_fin_two]
  simpa [HorizonModularData.modularInvariant, SKEFTHawking.PreModularData.modular,
    not_ne_iff] using hdet

/-- **`anomalyMatch` witness (ADW substrate).** The ADW chiral central charge
`c₋ = 8 N_f` (`WangBridge`) is a multiple of 8 for
every generation count `N_f`. -/
theorem adw_chiral_charge_vanishes_mod8 (N_f : ℤ) :
    chiralAnomalyVanishesMod8 (8 * (N_f : ℝ)) :=
  ⟨N_f, rfl⟩

/-- **`anomalyMatch` falsifier (Fibonacci is chiral).** `c₋(Fib) = 14/5` is
not a multiple of 8. -/
theorem fibonacci_chiral_violates_mod8 : ¬ chiralAnomalyVanishesMod8 (14 / 5) := by
  rintro ⟨k, hk⟩
  have hk' : (40 * k : ℤ) = 14 := by
    have : ((40 * k : ℤ) : ℝ) = 14 := by push_cast; linarith
    exact_mod_cast this
  omega

/-- **`anomalyMatch` falsifier (Ising is chiral).** `c₋(Ising) = 1/2 ∉ 8ℤ`. -/
theorem ising_chiral_violates_mod8 : ¬ chiralAnomalyVanishesMod8 (1 / 2) := by
  rintro ⟨k, hk⟩
  have hk' : (16 * k : ℤ) = 1 := by
    have : ((16 * k : ℤ) : ℝ) = 1 := by push_cast; linarith
    exact_mod_cast this
  omega

/-- **Cross-module bridge (anomaly-match ⟹ generation constraint).** If the horizon
chiral charge is the ADW value `c₋ = 8 N_f` (so `anomalyMatch` holds mod 8) and the
partition function is additionally fully modular-invariant (`24 ∣ c₋`), then
`3 ∣ N_f` — recovering `ModularInvarianceConstraint.modular_generation_constraint`. -/
theorem horizon_anomalyMatch_modular_forces_three_generations
    (N_f : ℕ) (hN : 0 < N_f) (h24 : (24 : ℤ) ∣ 8 * (N_f : ℤ)) : 3 ∣ N_f :=
  SKEFTHawking.modular_generation_constraint N_f hN h24

/-! ## §4 — Tracked-hypothesis bundle `H_HorizonBoundaryCondition` -/

/--
**Five requirements on a horizon record, a modular datum and an entropy function.** Each requirement
concerns one of the three. No field relates them. `Describes` in `HorizonModularWitness.lean` states
the relation between a record and a modular datum.

  - `positivity`: the entropy is non-negative for all positive areas.
  - `areaLeading`: `log d_max > 0`, so the record is not abelian.
  - `areaLaw`: `S(A)/A` tends to a positive constant for large areas. The constant is not compared
    with `log d_max`.
  - `secondLaw`: the entropy is monotone for areas from `A₀` on. An entropy formula for large areas
    need not be monotone at a few Planck areas.
  - `modularInvariant`: the S-matrix is non-degenerate. All data from `HorizonModularData.ofModular`
    have this property.

`su2k_kaulMajumdar_horizonBC` in `HorizonModularWitness.lean` shows that SU(2)_k with the
Kaul–Majumdar entropy meets all five for every `k ≥ 2`, with `A₀ = 6G`. This is about the formula, not
about the count at a fixed level, which has no logarithm (`HorizonFixedLevelCount.lean`). The condition does not select
one category: Fibonacci (`fibonacci_horizon_satisfies_H_HorizonBoundaryCondition`) and doubled
Fibonacci (`doubledFibonacci_witness`) meet it with a linear entropy.

The requirement `8 ∣ c₋` (`HorizonModularData.anomalyMatch`) is not a field, and `c₋` does not enter
the condition. `8 ∣ c₋` is necessary, and not sufficient, for a gapped edge. The cross-section of a
horizon is closed, so this reason does not apply to it, and the entropy count does not use the
requirement. Whether another argument requires it is open.
-/
structure H_HorizonBoundaryCondition (H : HorizonMTCBC)
    (M : HorizonModularData)
    (S_horizon : HorizonMTCBC → ℝ → ℝ) (A₀ : ℝ) : Prop where
  positivity       : ∀ A, 0 < A → 0 ≤ S_horizon H A
  areaLeading      : 0 < H.areaLawKappa
  areaLaw          : ∃ s : ℝ, 0 < s ∧ Tendsto (fun A => S_horizon H A / A) atTop (𝓝 s)
  secondLaw        : MonotoneOn (S_horizon H) (Set.Ici A₀)
  modularInvariant : M.modularInvariant

/-! ## §5 — Falsifier theorems for `H_HorizonBoundaryCondition` -/

/--
**F1 (positivity falsifier).** Any candidate `S_horizon` violating
`S ≥ 0` at a positive A is rejected.
-/
theorem H_HorizonBoundaryCondition_falsifier_positivity
    (H : HorizonMTCBC) (M : HorizonModularData) (S_horizon : HorizonMTCBC → ℝ → ℝ) {A₀ : ℝ}
    (A : ℝ) (hA : 0 < A) (hneg : S_horizon H A < 0) :
    ¬ H_HorizonBoundaryCondition H M S_horizon A₀ := by
  intro h
  exact absurd (h.positivity A hA) (not_le.mpr hneg)

/--
**F2 (non-abelian falsifier).** Any candidate violating `κ_C > 0` is
rejected. This is the abelian-MTC falsifier: pure-`d_a = 1` MTCs
(toric code, `D(ℤ_n)`) all give `d_max = 1`, hence `log d_max = 0`,
hence `κ_C = 0`, triggering F2.
-/
theorem H_HorizonBoundaryCondition_falsifier_logBound
    (H : HorizonMTCBC) (M : HorizonModularData) (S_horizon : HorizonMTCBC → ℝ → ℝ) {A₀ : ℝ}
    (hkap : H.areaLawKappa = 0) :
    ¬ H_HorizonBoundaryCondition H M S_horizon A₀ := by
  intro h
  exact absurd h.areaLeading (by rw [hkap]; exact lt_irrefl 0)

/--
**F3 (second-law falsifier).** Any candidate `S_horizon` that decreases
between two areas from `A₀` on is rejected.
-/
theorem H_HorizonBoundaryCondition_falsifier_secondLaw
    (H : HorizonMTCBC) (M : HorizonModularData) (S_horizon : HorizonMTCBC → ℝ → ℝ) {A₀ : ℝ}
    (A₁ A₂ : ℝ) (hA₁ : A₀ ≤ A₁) (hA : A₁ ≤ A₂) (hviol : S_horizon H A₂ < S_horizon H A₁) :
    ¬ H_HorizonBoundaryCondition H M S_horizon A₀ := by
  intro h
  exact absurd (h.secondLaw hA₁ (hA₁.trans hA) hA) (not_le.mpr hviol)

/-- **F4 (area-law falsifier).** An entropy with `S(A)/A → 0` is rejected. -/
theorem H_HorizonBoundaryCondition_falsifier_areaLaw
    (H : HorizonMTCBC) (M : HorizonModularData) (S_horizon : HorizonMTCBC → ℝ → ℝ) {A₀ : ℝ}
    (h0 : Tendsto (fun A => S_horizon H A / A) atTop (𝓝 0)) :
    ¬ H_HorizonBoundaryCondition H M S_horizon A₀ := by
  intro h
  obtain ⟨s, hs, hlim⟩ := h.areaLaw
  exact hs.ne' (tendsto_nhds_unique hlim h0)

/--
**F5.** The condition implies that some simple object has `quantum_dim > 1`, so the category is not
abelian, and that the entropy is non-negative and monotone for
`0 < A₁ ≤ A₂` with `A₀ ≤ A₁`.
-/
theorem H_HorizonBoundaryCondition_implies_nonabelian_envelope
    (H : HorizonMTCBC) (M : HorizonModularData) (S_horizon : HorizonMTCBC → ℝ → ℝ) {A₀ : ℝ}
    (h : H_HorizonBoundaryCondition H M S_horizon A₀)
    {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₀ : A₀ ≤ A₁) (hA : A₁ ≤ A₂) :
    (∃ a : Fin H.num_objects, 1 < H.quantum_dim a) ∧
    0 ≤ S_horizon H A₁ ∧ S_horizon H A₁ ≤ S_horizon H A₂ := by
  refine ⟨?_, h.positivity A₁ hA₁, h.secondLaw hA₀ (hA₀.trans hA) hA⟩
  -- areaLeading gives 0 < Real.log H.d_max ⇒ 1 < H.d_max ⇒ some d_a > 1.
  have h_log_pos : 0 < Real.log H.d_max := h.areaLeading
  have h_dmax_gt_one : 1 < H.d_max :=
    (Real.log_pos_iff H.d_max_pos.le).mp h_log_pos
  obtain ⟨a, ha⟩ := H.d_max_attained
  exact ⟨a, ha ▸ h_dmax_gt_one⟩

/--
**F2 falsifier — concrete abelian-MTC form.** If every simple object
of `H` has `quantum_dim = 1` (abelian MTC: toric code, `D(ℤ_n)`, etc.),
then `d_max = 1`, hence `log d_max = 0`, hence `areaLawKappa = 0`,
hence no `S_horizon` candidate can satisfy `H_HorizonBoundaryCondition`.

The requirement `areaLeading` excludes these categories by its definition. No derivation of the area law
from the category is involved.
-/
theorem abelian_MTC_falsifies_H_HorizonBoundaryCondition
    (H : HorizonMTCBC) (M : HorizonModularData) (S_horizon : HorizonMTCBC → ℝ → ℝ) {A₀ : ℝ}
    (h_abelian : ∀ a, H.quantum_dim a = 1) :
    ¬ H_HorizonBoundaryCondition H M S_horizon A₀ := by
  -- d_max ≤ 1 from h_abelian + d_max_upper; combined with one_le_d_max gives d_max = 1.
  have h_dmax_eq_one : H.d_max = 1 := by
    obtain ⟨a, ha⟩ := H.d_max_attained
    rw [← ha, h_abelian a]
  have h_kappa_zero : H.areaLawKappa = 0 := by
    unfold HorizonMTCBC.areaLawKappa
    rw [h_dmax_eq_one, Real.log_one]
  exact H_HorizonBoundaryCondition_falsifier_logBound H M S_horizon h_kappa_zero

/-! ## §6 — SU(2)_k Kaul-Majumdar specialization (Outcome-2 sub-corollary) -/

/--
**Concrete SU(2)_k Kaul-Majumdar instantiation.** A `HorizonMTCBC`
with `num_objects = k+1` and quantum dimensions `d_j = sin((2j+1)π/(k+2))/sin(π/(k+2))`
indexed by `j = 0, ..., k`. Wave 3 ships an *abstract* SU(2)_k constructor;
the concrete formalization of d_j lives in the existing `SU2kFusion` module.

Here we record the entropy candidate and prove the structural log
coefficient (its saddle-point limit is `gaussianSaddleAsymptotic`, now a theorem).
-/
noncomputable def kaulMajumdar_S_KM (G_N : ℝ) : ℝ → ℝ :=
  fun A => kaulMajumdarS A G_N 0

/-- Kaul-Majumdar entropy at A = 4 G_N is exactly 1 for `c₀ = 0`. -/
theorem kaulMajumdar_S_at_4GN (G_N : ℝ) (hG : 0 < G_N) :
    kaulMajumdarS (4 * G_N) G_N 0 = 1 := by
  unfold kaulMajumdarS
  have h4 : (4 : ℝ) * G_N / (4 * G_N) = 1 := by
    field_simp
  rw [h4]
  rw [Real.log_one]
  ring

/-- Kaul-Majumdar entropy is positive for `A` sufficiently large. -/
theorem kaulMajumdar_S_pos_at_e_squared (G_N : ℝ) (hG : 0 < G_N) :
    0 < kaulMajumdarS (4 * G_N * Real.exp 2) G_N 0 := by
  unfold kaulMajumdarS
  -- Reduced area = exp(2). log(exp 2) = 2. So S = exp(2) - (3/2)·2 + 0 = exp(2) - 3.
  have hpos : (0 : ℝ) < 4 * G_N := by positivity
  have h_red : 4 * G_N * Real.exp 2 / (4 * G_N) = Real.exp 2 := by
    field_simp
  rw [h_red, Real.log_exp]
  -- Goal: 0 < Real.exp 2 - 3 / 2 * 2 + 0
  have h_e2_gt : (3 : ℝ) < Real.exp 2 := by
    have h := Real.exp_one_gt_d9   -- e > 2.71828...
    -- exp(2) = (exp 1)^2 > 2.71^2 ≈ 7.34
    have h_pow : (2.71828 : ℝ)^2 < (Real.exp 1)^2 := by
      apply sq_lt_sq' <;> linarith [Real.exp_one_gt_d9]
    have h_exp_two : Real.exp 2 = (Real.exp 1)^2 := by
      rw [show (2 : ℝ) = 1 + 1 from by norm_num, Real.exp_add]
      ring
    rw [h_exp_two]
    nlinarith [h_pow]
  linarith

/-! ## §6.5 — Non-vacuous-instance witness (Fibonacci-shape) -/

/--
**Fibonacci-shape `HorizonMTCBC` instance.** A `HorizonMTCBC` carrying
two simple objects (vacuum + dominant), with quantum dimensions
`d_0 = 1`, `d_1 = (1 + √5)/2 = φ`, `d_max = φ`, and the Immirzi parameter of the count of `2j+1`
states.

The real-Fibonacci F-symbols and modular-S data are formalized in
`FibonacciMTC.lean` (proven, zero sorry, decide over `ℚ(√5)`);
this Lean structure is the BC-data carrier shape used by Wave 3
without re-formalizing the categorical content.
-/
noncomputable def fibonacciHorizonBC : HorizonMTCBC where
  num_objects := 2
  num_pos := by decide
  quantum_dim := fun a => if a.val = 0 then 1 else (1 + Real.sqrt 5) / 2
  quantum_dim_pos := by
    intro a
    by_cases h : a.val = 0
    · simp [h]
    · simp [h]
      have h5 : (0 : ℝ) ≤ 5 := by norm_num
      have hsqrt : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg _
      linarith
  unit_obj := ⟨0, by decide⟩
  quantum_dim_unit := by simp
  d_max := (1 + Real.sqrt 5) / 2
  d_max_attained := by
    refine ⟨⟨1, by decide⟩, ?_⟩
    simp
  d_max_upper := by
    intro a
    by_cases h : a.val = 0
    · simp [h]
      have h5 : (4 : ℝ) ≤ 5 := by norm_num
      have hsqrt : Real.sqrt 4 ≤ Real.sqrt 5 :=
        Real.sqrt_le_sqrt h5
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2^2 from by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    · simp [h]
  dominant_obj := ⟨1, by decide⟩
  γ_immirzi := 0.27406685823283
  γ_pos := by norm_num

/--
**Non-vacuous F2 witness.** The Fibonacci-shape `HorizonMTCBC` has
`areaLawKappa = log φ > 0`, witnessing that the bundle can be
satisfied non-vacuously (in contrast to the abelian falsifier).
-/
theorem fibonacci_horizon_areaLawKappa_pos :
    0 < fibonacciHorizonBC.areaLawKappa := by
  unfold HorizonMTCBC.areaLawKappa fibonacciHorizonBC
  -- d_max = (1 + √5)/2 > 1 since √5 > 1.
  apply Real.log_pos
  -- Goal: 1 < (1 + sqrt 5) / 2
  have h5 : (1 : ℝ) ≤ 5 := by norm_num
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 5 := by
    have h1 : Real.sqrt 1 ≤ Real.sqrt 5 := Real.sqrt_le_sqrt h5
    rwa [Real.sqrt_one] at h1
  have h_strict : (1 : ℝ) < Real.sqrt 5 := by
    have h4lt5 : (4 : ℝ) < 5 := by norm_num
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2^2 from by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have : (1 : ℝ) < Real.sqrt 4 := by rw [h4]; norm_num
    linarith [Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 4) h4lt5]
  linarith

/-! ## §6.7 — The area coefficient, and Fibonacci as an example -/

/-- A linear entropy `κ·A` with `κ ≠ 1/(4G)` differs from the Kaul–Majumdar value at `A = 4G`, where
the logarithm vanishes. This compares two entropy functions. Despite its name it does not involve
`H_HorizonBoundaryCondition`. -/
theorem H_HorizonBoundaryCondition_falsifier_quarterCoefficient
    (G_N : ℝ) (hG : 0 < G_N) (κ : ℝ) (hκ : κ ≠ 1 / (4 * G_N)) :
    κ * (4 * G_N) ≠ kaulMajumdarS (4 * G_N) G_N 0 := by
  have h4 : (4 : ℝ) * G_N ≠ 0 := ne_of_gt (by positivity)
  rw [kaulMajumdar_S_at_4GN G_N hG]
  intro hcontra
  exact hκ ((eq_div_iff h4).mpr hcontra)

/-- A linear entropy with a positive coefficient follows an area law. -/
theorem tendsto_linear_entropy (κ : ℝ) : Tendsto (fun A : ℝ => κ * A / A) atTop (𝓝 κ) :=
  tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun _ hA => (mul_div_cancel_right₀ κ hA).symm)

/-- **Fibonacci meets the condition with a linear entropy.** The dimensions and the
S-matrix belong to Fibonacci, and so does `c₋ = 14/5`, which the condition does not use. The entropy `κA` is chosen, not derived. -/
theorem fibonacci_horizon_satisfies_H_HorizonBoundaryCondition (A₀ : ℝ) :
    H_HorizonBoundaryCondition fibonacciHorizonBC
      (HorizonModularData.mk FibonacciMTC.fibData (14 / 5))
      (fun H A => H.areaLawKappa * A) A₀ where
  positivity := fun _ hA => mul_nonneg fibonacciHorizonBC.areaLawKappa_nonneg hA.le
  areaLeading := fibonacci_horizon_areaLawKappa_pos
  areaLaw := ⟨_, fibonacci_horizon_areaLawKappa_pos, tendsto_linear_entropy _⟩
  secondLaw := fun _ _ _ _ hA =>
    mul_le_mul_of_nonneg_left hA fibonacciHorizonBC.areaLawKappa_nonneg
  modularInvariant := FibonacciMTC.fib_modular

/-! ## §7 — Bridge to LinearizedEFE (Wave 1 anchor) -/

/--
**Bridge to Wave 1's emergent Newton constant.** The leading 1/(4 G_N)
coefficient in the Kaul-Majumdar formula is matched, via the Immirzi γ
tuning, to Wave 1's Sakharov-Adler emergent `G_N^emerg = α_ADW · 12π/(N_f Λ²)`.
This theorem records the algebraic shape of the matching condition: at
`G_N = G_N^emerg`, the leading coefficient is `1/(4 G_N^emerg)`.
-/
theorem kaul_majumdar_leading_matches_G_N_emerg
    (Λ N_f α_ADW : ℝ) (hΛ : 0 < Λ) (hN : 0 < N_f) (hα : 0 < α_ADW) :
    let G_N_emerg := SKEFTHawking.LinearizedEFE.G_N_emerg Λ N_f α_ADW
    0 < G_N_emerg ∧ kaulMajumdarS (4 * G_N_emerg) G_N_emerg 0 = 1 := by
  refine ⟨?_, ?_⟩
  · exact SKEFTHawking.LinearizedEFE.G_N_emerg_pos hΛ hN hα
  · exact kaulMajumdar_S_at_4GN _ (SKEFTHawking.LinearizedEFE.G_N_emerg_pos hΛ hN hα)

/-! ## §8 — Module summary -/

/-! ### Summary

`BHEntropyMicroscopic.lean` ships the Wave 3 Kaul-Majumdar SU(2)_k
closed-form sub-corollary together with the abstract Outcome-3
tracked-hypothesis bundle for the general MTC case at the horizon:

- `kaulMajumdarS` — closed-form `A/(4 G_N) − (3/2) log(A/(4 G_N)) + c_0`.
- `kaul_majumdar_log_decomposition` — −3/2 = (−1/2) + (−1) (Gaussian + singlet).
- `gaussianSaddleAsymptotic` — the genuine per-`G_N` `O(1/A)` saddle-point rate (Wave 7C; no longer an axiom).
- `senFourDimSchwarzschildLogCoeff` + `sen_4d_disagrees_with_kaul_majumdar`
  — it differs from the loop-gravity `−2` in the same variable (`kaulMajumdar_density_per_mass`).
- `HorizonMTCBC` — abstract MTC data carrier (positive quantum dims,
  unit object, attainable d_max, Immirzi γ).
- `HorizonModularData` + `chiralAnomalyVanishesMod8` (§3.7, Wave 8) — companion
  modular datum (`S`-matrix + `c₋`) and the `8 ∣ c₋` Walker–Wang predicate, with
  witnesses (`fibonacci_satisfies_modularInvariant`, `adw_chiral_charge_vanishes_mod8`),
  falsifiers (`fibonacci_chiral_violates_mod8`, `ising_chiral_violates_mod8`), and the
  generation bridge `horizon_anomalyMatch_modular_forces_three_generations`.
- `H_HorizonBoundaryCondition` — five conditions (positivity, areaLeading, areaLaw, secondLaw from
  an area `A₀` on, modularInvariant). SU(2)_k with the Kaul–Majumdar formula meets them for `k ≥ 2`
  (`su2k_kaulMajumdar_horizonBC` in `HorizonModularWitness.lean`).
- Falsifier theorems `H_HorizonBoundaryCondition_falsifier_*`: `_positivity`, `_logBound`,
  `_areaLaw`, `_secondLaw`. `H_HorizonBoundaryCondition_falsifier_quarterCoefficient` compares two entropy
  functions and is not a falsifier of the condition, despite its name.
- `H_HorizonBoundaryCondition_implies_nonabelian_envelope` — some object has dimension above 1, and
  the entropy is non-negative and monotone at positive areas from `A₀` on.
- `abelian_MTC_falsifies_H_HorizonBoundaryCondition` — concrete F2 path.
- `kaulMajumdar_S_at_4GN` + `kaulMajumdar_S_pos_at_e_squared` — concrete
  numerical anchors.
- `kaul_majumdar_leading_matches_G_N_emerg` — bridge to Wave 1's
  `G_N_emerg`.

**Open.** No published derivation fixes the category for the ADW substrate, and the condition does
not select one. Fibonacci (`c₋ = 14/5`) and Ising (`c₋ = 1/2`) do not meet the separate requirement
`8 ∣ c₋`. The ADW value `c₋ = 8 N_f` meets it. The leading-coefficient `1/4` itself
remains the Immirzi γ-tuning at this level; its induced-gravity derivation
(Frolov–Fursaev) is the separate Wave-9 program (Phase 6a roadmap, Gate A.2).
-/

end SKEFTHawking.BHEntropyMicroscopic
