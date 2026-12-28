import SKEFTHawking.Basic
import SKEFTHawking.LinearizedEFE
import SKEFTHawking.BHEntropyMicroscopic
import Mathlib

/-!
# BCH Four Laws + Regime Partition for Emergent-Gravity ADW Black Holes

## Overview

Phase 6a Wave 5 (re-shipped 2026-04-26 around the corrected primary-source
anchor; citation attribution re-verified 2026-08-15). Formalizes the
conditional mechanics slots and local profile signs in two regimes —
Schwarzschild and acoustic — separated by a critical mass `M_c` set by ADW
substrate parameters `(α_ADW, Λ_UV, N_f)`. The classifier is a
model ansatz. The derived profile criterion gives
*opposite local signs* under its explicit trajectory and domain hypotheses:

- **Schwarzschild regime** (`b.M > M_c`): `dT_H/dt > 0` during evaporation
  (BH heats as it loses mass, Hawking 1975, finite t-evap).
- **Acoustic regime** (`b.M < M_c`): `dT_H/dt < 0` during evaporation
  (the local affine nozzle profile cools on its supplied short-time domain), per
  Balbinot–Fagnocchi–Fabbri, *Quantum Effects in Acoustic
  Black Holes: the Backreaction*, **Phys. Rev. D 71, 064019 (2005)**,
  arXiv:gr-qc/0405098, **Eq. (Tsonic)**:

      T(t) = (ℏc/2π) · κ · [1 − (563/720π) · ε · κ³ · c · A_0 · t]

  with extrapolation `t ~ 1/T³`, asymptotic `T → 0` in infinite time.

  ⚠️ **Scope of the anchor.** Balbinot 2005 computes a *sonic* hole in a
  Laval nozzle under one-dimensional flow, and assumes the sound speed
  `c` is **constant** (§IV, "Let us further assume the sound velocity c
  constant"). It is *not* a Bose–Einstein-condensate result: the paper
  says of the condensate case that "the sound velocity c is not constant,
  but proportional to ρ^(1/2). This will be discussed elsewhere." A
  condensate cooling sign requires its own derivation; neither this formula
  nor the classifier establishes it.

The condensate model in `src/wkb/backreaction.py` steps a coupled
quasi-static density evolution. `AcousticCoolingLaw.lean` solves it. When
the horizon width follows the healing length the law is the exponential
`κ(t) = κ_0 · exp(-t/τ_cool)`, the form of `T_H_acoustic_evolution` below.
When the width is fixed, the condensate is used up at `t = τ_cool`. This
file takes the exponential as a chosen profile and does not import that
derivation. Its monotonicity is also separate from the local affine nozzle
derivative.
`regime_partition_criterion` transports supplied signs;
`regime_partition_profile_criterion` derives signs from local profiles.
Neither proves physical ADW branch selection, a late-time law or a
quantitative remainder estimate. Physical first/zeroth/third laws, acoustic
energy/entropy balance and microscopic action/exterior/mass matching remain
open; `ADWSecondLaw` records an externally supplied scalar sign.

## Provenance correction (2026-04-26-2230)

The initial Wave 5 ship (2026-04-26-0830) used a **Schottky-saturation
form** `T_H(M) = T_H,0 · (1 − (M/M_c)²)` attributed to Jacobson–Koike
2002 cond-mat/0205174 Eq. (13). Stage 9 figure-reviewer flagged a
slope-sign annotation contradicting the plotted curve. Verbatim
TeX-source verification (saved at
`Lit-Search/Phase-6a/primary-sources/{JacobsonKoike2002, JacobsonVolovik1998,
Balbinot2005PRD}.source/`)
revealed the deep research conflated **two different analog systems**:

- JK 2002 is for a **³He-A thin-film moving domain wall**, which moves at
  `v < c_⊥` with horizons at `c(x_h) = ±v`:
  `T_H(v) = T_H(0)·(1 − v²/c_⊥²)`, `T_H(0) = ℏc_⊥/(2πd)`.
  `dT_H/dv < 0` monotonically; radiation slows v ⇒ `T_H ↑` toward the
  **non-zero** constant `T_H(0)` (heats, like Schwarzschild).
- Balbinot 2005 (gr-qc/0405098) is for a **sonic (Laval-nozzle,
  constant-c) hole**: `dT_H/dt < 0` (cools, like near-extremal RN).
- Balbinot 2005 §"Fate of the acoustic black hole" **explicitly
  contrasts** the two: "*other analog models like a thin film of
  ³He-A with a moving domain wall [Jacobson] seem to show a
  non-vanishing end-temperature of the evaporation process*."
  ⚠️ Balbinot's `\bibitem{jacobson}` for that contrast resolves to
  Jacobson–Volovik, *JETP Lett.* **68**, 874 (1998) together with
  Jacobson–Koike cond-mat/0205174 — both thin-film works. It does
  **not** resolve to PRD 58, 064021, which is absent from Balbinot's
  reference list.

The wave was rewritten around Balbinot 2005 as the primary cooling
anchor. **JK 2002 alone is the heating contrast case**; see the
JV-1998 correction below. Stage-14 process review at
`papers/AutomatedReviews/2026-04-26-2230-wave5-process/deep_research_analog_conflation.md`.

## Attribution correction (2026-08-15)

The 2026-04-26 note above recorded JV 1998 (PRD **58**, 064021,
arXiv:cond-mat/9801308) beside JK 2002 as a *heating* contrast case,
and asserted that its §VIII prose was inconsistent with its own
equations. **Both halves were wrong, and the two ³He-A systems had been
swapped.** Re-verified against the full text (arXiv TeX source and the
published PDF):

- JV 1998 is a **planar soliton moving in bulk ³He-A**, not a thin film.
  Its horizon exists **only above** `c_⊥`: "The horizons appear in the
  moving soliton if `v > c_⊥`" (§V), and Eq. (5.2) requires
  `cos²α(z_h) = (v² − c_⊥²)/(v_F² − c_⊥²)`.
- Its surface gravity, Eq. (5.7), is
  `κ = (v_F/d)·(1 − v²/v_F²)·√[(1 − c_⊥²/v²)/(1 − c_⊥²/v_F²)]`,
  so `κ → 0` — and hence `T_H = ℏκ/(2π k_B) → 0` — as back-reaction
  slows the soliton toward `c_⊥` from above.
- §VIII therefore **agrees** with the equations: "*The Hawking
  temperature is fairly constant until, as v approaches c_⊥, T_H goes to
  zero. This is unlike the evaporation of a neutral black hole which
  gets hotter as it shrinks. It is rather like the Hawking radiation
  from a black hole with a large magnetic charge which cannot be
  discharged and so cools as it evaporates and approaches an extremal
  black hole.*"

**JV 1998 sits on the cooling side, with Balbinot 2005.** The
"back-reaction slows v, so T_H rises" reasoning belongs to the JK 2002
thin film, where the horizon exists for `v < c_⊥` and `T_H` stays finite
at `v = 0`. Two textures in the *same* superfluid evaporate in opposite
directions, which is why a mass criterion rather than an analogy is
needed.

## Scoping mode

**Outcome-3 (tracked-hypothesis), with primary-source anchors on both
regime sides.** The ADW-substrate-specific partition critical mass
`M_c = (N_f · Λ_UV) / (12π · α_ADW)` is project-original ansatz; both
regime sides have published primary sources for their evaporation
dynamics:

1. **Schwarzschild branch** (`M > M_c`): textbook Hawking 1975 result;
   `T_H = ℏ/(8π M)` decreases with M, but during evaporation
   `dM/dt < 0` so `dT_H/dt > 0` (heats); finite evaporation time
   `t_evap ~ M³`.
2. **Acoustic branch** (`M < M_c`): Balbinot 2005 Eq. Tsonic gives
   linear-in-t cooling, extrapolation `t ~ 1/T³` ⇒ `T → 0` at infinite
   time; analog of near-extremal Reissner–Nordström. Same sign as the
   JV-1998 moving soliton, whose `κ → 0` at `v → c_⊥⁺` is an
   independent primary-source realization of this branch.
3. **Third-law motivation, not a formalized law**: Balbinot's late-time
   `t ~ 1/T³` is an extrapolation; the local profile criterion does not
   establish an affine-time statement. Classical literature carries Kehle–Unger 2022
   caveat (arXiv:2211.15742) for charged-scalar matter sectors;
   restored under Reall (arXiv:2410.11956) BPS local mass-charge
   inequality.
4. **Second law**: the nonnegative divergence of a supplied entropy current is a
   hypothesis of the mechanics structure. Glorioso–Liu's local-equilibrium
   SK-EFT result motivates the sign.

## Cross-wave connections

- **Wave 1** (`LinearizedEFE.G_N_emerg`): provides the G_N^emerg whose
  positivity the bundles record. The first law
  `dM = (κ / (8π G_N^emerg)) dA + ...` motivates this and is not stated.
- **Wave 2** (`c_GW = c · √χ_vest`): `ADWParams` carries `χ_vest` and
  its positivity for this link. No result in this module uses it.
- **Wave 3** (`HorizonMTCBC` + `kaulMajumdarS`): the bridge theorem
  shows that the Kaul–Majumdar entropy is positive at the area
  `4 · G_N · exp(2)`. Reading this as weak Nernst preserved and strong
  Nernst violated assumes that this area is the `T = 0` state of the
  acoustic regime, which is not proved here.

## Anti-pattern audit (4-pattern check, post-Stage-13 strengthened)

1. **No ∃-absorption.** `Regime` is an inductive type; `classify` is a
   function, not an existential. M_c is a definite expression, not
   `∃ M_c, P(M_c)`. The `H_RegimePartition` sign-of-dT_H/dt fields take
   the rate as an *externally-supplied* parameter, not an existential.
2. **Which bundle fields carry information.** Each `FourLaws_*` bundle
   has three fields (firstLaw, secondLaw, evap_dT_dt sign). The
   positivity of `G_N_emerg_eval` in the first and of `b.A` in the
   second hold automatically, by `G_N_emerg_eval_pos` and `b.A_pos`. The
   entropy-divergence sign, the evaporation sign and the acoustic
   first-law value of `delta` are genuine assumptions. The zeroth law
   (κ-constancy on horizon) and third law (Israel strong form) are
   *deferred* to Phase 6f.1 / 6f.5 classical-GR infrastructure rather
   than shipped as `True` placeholders.
3. **No trivial-multiplication-as-physics.** `M_c = (N_f · Λ_UV) /
   (12π α_ADW)` is a *ratio of three independently-specified
   parameters*; the comparator `M ⋛ M_c` is a non-trivial decidable
   predicate.
4. **No new axioms.** Physical inputs enter as explicit hypotheses or
   tracked-hypothesis bundles. The local profile derivatives are proved
   from their stated profiles.

## References

- **R. Balbinot, S. Fagnocchi, A. Fabbri**, *Quantum
  Effects in Acoustic Black Holes: the Backreaction*, **Phys. Rev. D
  71, 064019 (2005)**, arXiv:gr-qc/0405098. Eq. (Tsonic) — primary
  cooling anchor for the acoustic regime. **Scope: a sonic hole in a
  Laval nozzle at constant sound speed, one-dimensional flow; the
  condensate case is explicitly deferred by the authors.** TeX source
  preserved at
  `Lit-Search/Phase-6a/primary-sources/Balbinot2005PRD.source/acusticpap.tex`.
- **S.W. Hawking**, *Particle creation by black holes*, Commun. Math.
  Phys. **43**, 199 (1975) — primary anchor for the Schwarzschild
  regime: `T_H = ℏ/(8π M)`, finite t-evap.
- T.A. Jacobson, T. Koike, *Artificial Black Holes*, World Scientific
  (2002), arXiv:cond-mat/0205174 — **the heating contrast case** (³He-A
  thin-film moving domain wall at `v < c_⊥`; `T_H` rises to the non-zero
  constant `T_H(0)` as radiation slows the wall; cited per Balbinot
  2005's own contrast statement).
- T.A. Jacobson, G.E. Volovik, Phys. Rev. D **58**, 064021 (1998),
  arXiv:cond-mat/9801308 — **a second cooling case, not a contrast
  case**: a planar soliton in bulk ³He-A whose horizon exists only for
  `v > c_⊥`, with Eq. (5.7) sending `κ → 0` as back-reaction slows the
  soliton to `c_⊥`. Its §VIII prose ("cools as it evaporates and
  approaches an extremal black hole") is *consistent* with its own
  equations. TeX source preserved at
  `Lit-Search/Phase-6a/primary-sources/JacobsonVolovik1998.source/`.
- C. Kehle, R. Unger, J. Eur. Math. Soc. (2025) DOI 10.4171/JEMS/1591,
  arXiv:2211.15742 — third-law disproof under charged-scalar matter.
- H.S. Reall, Phys. Rev. D **110**, 124059 (2024), arXiv:2410.11956 —
  BPS restoration of the third law.
- P. Glorioso, H. Liu, arXiv:1612.07705, §III.B, Eq. (3.36), local
  entropy production order by order in the derivative expansion.
-/

namespace SKEFTHawking.BHThermodynamicsFourLaws

open Real

/-! ## §1 — Regime classifier -/

/--
**Regime classification for emergent-gravity black holes.**

`Schwarzschild` regime: above the critical mass `M_c`. Hawking 1975
classical thermodynamics applies. Evaporation ⇒ `dM/dt < 0`,
`dT_H/dt > 0` (heats), `C(M) < 0`, finite t-evap.

`Acoustic` regime (`ADWExtremality` constructor name retained for
backward bibliographic continuity): below the critical mass `M_c`.
The local affine nozzle model motivates cooling under its stated domain
and parameter assumptions. Physical ADW matching, late-time behavior and
the third law do not follow from this constructor.

`Boundary` regime: exactly `M = M_c`. The crossover; both regime
descriptions degenerate.
-/
inductive Regime
  | Schwarzschild
  | Boundary
  | ADWExtremality
  deriving DecidableEq, Repr

/-! ## §2 — Black-hole and ADW-substrate data carriers -/

/--
**Black-hole observables.** Mass M, charge Q, angular momentum J,
horizon area A, horizon radius r_h, Hawking temperature T_H, surface
gravity κ. Positivity is assumed only for M, A and r_h.

The MTC structure for the horizon Hilbert space is supplied separately
via Wave 3's `HorizonMTCBC`; this carrier holds only the bulk-thermodynamic
observables.
-/
structure BHData where
  M       : ℝ
  Q       : ℝ
  J       : ℝ
  A       : ℝ
  r_h     : ℝ
  T_H     : ℝ
  κ       : ℝ
  M_pos   : 0 < M
  A_pos   : 0 < A
  r_h_pos : 0 < r_h

/--
**ADW substrate parameters.** Emergent-gravity coefficient α_ADW (Wave 1
tracked hypothesis), UV cutoff Λ_UV, two-component fermion count N_f
(a Dirac field counts twice; real-valued for compatibility with
`LinearizedEFE.G_N_emerg`'s real signature), and vestigial-phase susceptibility χ_vest (Wave 2 substrate parameter, enters
via c_GW = c · √χ_vest).
-/
structure ADWParams where
  α_ADW   : ℝ
  Λ_UV    : ℝ
  N_f     : ℝ
  χ_vest  : ℝ
  α_pos   : 0 < α_ADW
  Λ_pos   : 0 < Λ_UV
  N_pos   : 0 < N_f
  χ_pos   : 0 < χ_vest

namespace ADWParams

/-- Wave-1 emergent Newton constant evaluated at the substrate
parameters: `G_N^emerg = α_ADW · 12π / (N_f · Λ_UV²)`. Wraps
`LinearizedEFE.G_N_emerg`. -/
noncomputable def G_N_emerg_eval (p : ADWParams) : ℝ :=
  SKEFTHawking.LinearizedEFE.G_N_emerg p.Λ_UV p.N_f p.α_ADW

theorem G_N_emerg_eval_pos (p : ADWParams) : 0 < p.G_N_emerg_eval := by
  unfold G_N_emerg_eval
  exact SKEFTHawking.LinearizedEFE.G_N_emerg_pos p.Λ_pos p.N_pos p.α_pos

end ADWParams

/-! ## §3 — Critical mass `M_c` and the regime classifier -/

/--
**Default critical-mass scaling, dimensional ansatz.** Per the Wave 5
deep-research §3 dimensional analysis with `G_N^emerg = α_ADW · 12π /
(N_f Λ²)` and `[M] = [G_N]^{-1} · [length]`, the natural microscopic
scaling is

    M_c ~ (N_f · Λ_UV) / (12π · α_ADW)

This default is *consistent with* (but not derived from) Sakharov–Visser
scaling 1/G_N ∝ N_f Λ². It is **not** a quoted equation in any primary
ADW paper and is **project-original**.

**Scope.** The cutoff identities below prove algebraic consequences of
these definitions. They do not determine the physical crossover coefficient.
-/
noncomputable def M_c (p : ADWParams) : ℝ :=
  p.N_f * p.Λ_UV / (12 * Real.pi * p.α_ADW)

theorem M_c_pos (p : ADWParams) : 0 < M_c p := by
  unfold M_c
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hnum : 0 < p.N_f * p.Λ_UV := mul_pos p.N_pos p.Λ_pos
  have hden : 0 < 12 * Real.pi * p.α_ADW :=
    mul_pos (by positivity) p.α_pos
  exact div_pos hnum hden

/-- The bare Sakharov coupling retains the ADW coefficient in the cutoff length. -/
theorem G_N_sakharov_mul_M_c_eq_inv_alpha_cutoff (p : ADWParams) :
    LinearizedEFE.G_N_sakharov p.Λ_UV p.N_f * M_c p = 1 / (p.α_ADW * p.Λ_UV) := by
  have hΛ : p.Λ_UV ≠ 0 := ne_of_gt p.Λ_pos
  have hN : p.N_f ≠ 0 := ne_of_gt p.N_pos
  have hα : p.α_ADW ≠ 0 := ne_of_gt p.α_pos
  unfold LinearizedEFE.G_N_sakharov M_c
  field_simp [hΛ, hN, hα, Real.pi_ne_zero]

/-- The emergent coupling gives the cutoff length for the defined critical mass. -/
theorem G_N_emerg_eval_mul_M_c_eq_inv_cutoff (p : ADWParams) :
    p.G_N_emerg_eval * M_c p = 1 / p.Λ_UV := by
  have hΛ : p.Λ_UV ≠ 0 := ne_of_gt p.Λ_pos
  have hα : p.α_ADW ≠ 0 := ne_of_gt p.α_pos
  unfold ADWParams.G_N_emerg_eval LinearizedEFE.G_N_emerg
  rw [mul_assoc, G_N_sakharov_mul_M_c_eq_inv_alpha_cutoff]
  field_simp [hΛ, hα]

/-- The bare and emergent cutoff lengths coincide exactly at unit ADW coefficient. -/
theorem bare_mul_M_c_eq_emerg_mul_M_c_iff (p : ADWParams) :
    LinearizedEFE.G_N_sakharov p.Λ_UV p.N_f * M_c p = p.G_N_emerg_eval * M_c p ↔
      p.α_ADW = 1 := by
  have hΛ : p.Λ_UV ≠ 0 := ne_of_gt p.Λ_pos
  have hαΛ : p.α_ADW * p.Λ_UV ≠ 0 := mul_ne_zero (ne_of_gt p.α_pos) hΛ
  rw [G_N_sakharov_mul_M_c_eq_inv_alpha_cutoff, G_N_emerg_eval_mul_M_c_eq_inv_cutoff]
  constructor
  · intro h
    have hcross := (div_eq_div_iff hαΛ hΛ).mp h
    apply mul_right_cancel₀ hΛ
    simpa using hcross.symm
  · intro h
    rw [h, one_mul]

/--
**Decidable regime classifier.** Returns the regime of a given BH at
the given ADW substrate by comparing `M` against the critical mass `M_c`.

**Anti-pattern audit.** Function, not existential.
-/
noncomputable def classify (b : BHData) (p : ADWParams) : Regime :=
  if b.M > M_c p then .Schwarzschild
  else if b.M < M_c p then .ADWExtremality
  else .Boundary

theorem classify_Schwarzschild_iff
    (b : BHData) (p : ADWParams) :
    classify b p = .Schwarzschild ↔ b.M > M_c p := by
  unfold classify
  by_cases h : b.M > M_c p
  · simp [h]
  · simp only [h, if_false]
    by_cases h2 : b.M < M_c p
    · simp [h2]
    · simp [h2]

theorem classify_ADWExtremality_iff
    (b : BHData) (p : ADWParams) :
    classify b p = .ADWExtremality ↔ b.M < M_c p := by
  unfold classify
  by_cases h : b.M > M_c p
  · have hne : ¬ b.M < M_c p := not_lt.mpr (le_of_lt h)
    simp [h, hne]
  · simp only [h, if_false]
    by_cases h2 : b.M < M_c p
    · simp [h2]
    · simp [h2]

theorem classify_Boundary_iff
    (b : BHData) (p : ADWParams) :
    classify b p = .Boundary ↔ b.M = M_c p := by
  unfold classify
  by_cases h : b.M > M_c p
  · have hne : b.M ≠ M_c p := ne_of_gt h
    simp [h, hne]
  · simp only [h, if_false]
    by_cases h2 : b.M < M_c p
    · have hne : b.M ≠ M_c p := ne_of_lt h2
      simp [h2, hne]
    · simp only [h2, if_false]
      have h_le : b.M ≤ M_c p := not_lt.mp h
      have h_ge : M_c p ≤ b.M := not_lt.mp h2
      exact ⟨fun _ => le_antisymm h_le h_ge, fun _ => trivial⟩

/-! ## §4 — Time-evolution Hawking-temperature forms

Two temperature profiles, one per regime. The Schwarzschild form is
Hawking's. The acoustic exponential is illustrative and is not taken from
a primary source. Both are positive on their stated domains.
-/

/--
**Illustrative exponential cooling profile.**

    T_H_acoustic_evolution(T_H,0, τ_cool, t) = T_H,0 · exp(-t / τ_cool)

This representative is distinct from the constant-c nozzle's local affine
leading-order formula. Its positivity and strict decrease do not establish
an exact nozzle history, condensate cooling or a physical late-time law.
-/
noncomputable def T_H_acoustic_evolution (T_H0 τ_cool t : ℝ) : ℝ :=
  T_H0 * Real.exp (-t / τ_cool)

/-- At `t = 0` the acoustic profile equals its initial value `T_H,0`. -/
theorem T_H_acoustic_evolution_at_zero (T_H0 τ_cool : ℝ) :
    T_H_acoustic_evolution T_H0 τ_cool 0 = T_H0 := by
  unfold T_H_acoustic_evolution
  rw [neg_zero, zero_div, Real.exp_zero, mul_one]

/-- Positivity of the acoustic profile when `T_H,0 > 0`. -/
theorem T_H_acoustic_evolution_pos {T_H0 : ℝ} (hT0 : 0 < T_H0)
    (τ_cool t : ℝ) : 0 < T_H_acoustic_evolution T_H0 τ_cool t := by
  unfold T_H_acoustic_evolution
  exact mul_pos hT0 (Real.exp_pos _)

/-- Strict decrease of the illustrative exponential for positive initial
 temperature and timescale; separate from the affine nozzle criterion. -/
theorem T_H_acoustic_evolution_strict_decreasing {T_H0 τ_cool : ℝ}
    (hT0 : 0 < T_H0) (hτ : 0 < τ_cool)
    {t₁ t₂ : ℝ} (h : t₁ < t₂) :
    T_H_acoustic_evolution T_H0 τ_cool t₂ < T_H_acoustic_evolution T_H0 τ_cool t₁ := by
  unfold T_H_acoustic_evolution
  have h_arg : -t₂ / τ_cool < -t₁ / τ_cool := by
    apply (div_lt_div_iff_of_pos_right hτ).mpr
    linarith
  have h_exp : Real.exp (-t₂ / τ_cool) < Real.exp (-t₁ / τ_cool) :=
    Real.exp_lt_exp.mpr h_arg
  exact mul_lt_mul_of_pos_left h_exp hT0

/--
**Schwarzschild Hawking temperature.** Textbook form
`T_H = ℏc³/(8π G_N k_B M)` (Hawking 1975), written with
`ℏ = c = G_N = k_B = 1`. A function of bulk mass M only. The emergent
`G_N_emerg_eval` does not enter; restoring a positive `G_N` rescales the
temperature and leaves its sign and monotonicity unchanged.
-/
noncomputable def T_H_schwarzschild (M : ℝ) : ℝ :=
  1 / (8 * Real.pi * M)

theorem T_H_schwarzschild_pos {M : ℝ} (hM : 0 < M) :
    0 < T_H_schwarzschild M := by
  unfold T_H_schwarzschild
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  exact div_pos one_pos (by positivity)

/-- **Schwarzschild T_H is strictly decreasing in M.** Standard
Hawking-1975 result. During evaporation `dM/dt < 0`, so combined with
this monotonicity gives `dT_H/dt > 0` — the "heating as evaporates"
regime sign. -/
theorem T_H_schwarzschild_strict_decreasing
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (h : M₁ < M₂) :
    T_H_schwarzschild M₂ < T_H_schwarzschild M₁ := by
  unfold T_H_schwarzschild
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hM₂ : 0 < M₂ := lt_trans hM₁ h
  have hd₁ : 0 < 8 * Real.pi * M₁ := by positivity
  have hd₂ : 0 < 8 * Real.pi * M₂ := by positivity
  have hdens : 8 * Real.pi * M₁ < 8 * Real.pi * M₂ := by
    have : 8 * Real.pi > 0 := by positivity
    nlinarith
  exact one_div_lt_one_div_of_lt hd₁ hdens

/-! ## §5 — Conditional entropy-production sign -/

/--
The supplied entropy-current divergence `entropy_div` is nonnegative and
the horizon area is positive. Glorioso–Liu (arXiv:1612.07705, §III.B,
Eq. (3.36)) motivates the sign through a local-equilibrium SK-EFT derivation
order by order in derivatives. The physical identification of that current
with a horizon current remains a separate obligation.
-/
structure ADWSecondLaw (b : BHData) (p : ADWParams) (entropy_div : ℝ) : Prop where
  entropy_divergence_nonneg    : 0 ≤ entropy_div
  horizon_area_link_consistent : 0 < b.A

/-! ## §6 — Tracked-hypothesis bundle `H_RegimePartition`

**Wave 5 load-bearing tracked hypothesis (corrected 2026-04-26-2230).**
The ADW-substrate-specific partition critical mass `M_c` is project
ansatz; the regime sign-of-dT_H/dt claims are primary-source-grounded:

- **Schwarzschild branch** (`b.M > M_c p`): `dT_H/dt > 0` during
  evaporation. Standard Hawking 1975 result combined with
  `T_H_schwarzschild_strict_decreasing` (M↓ ⇒ T↑) and `dM/dt < 0`.
- **Acoustic branch** (`b.M < M_c p`): `dT_H/dt < 0` during
  evaporation. Balbinot 2005 Eq. Tsonic is the primary anchor;
  `balbinotAffine_deriv` proves the sign for its local affine profile.
  `T_H_acoustic_evolution_strict_decreasing` concerns only the
  illustrative exponential.

The rate `dT_dt_evap` is supplied as an **externally-supplied real
parameter** (not an existential), so the bundle constrains its sign
without ∃-absorption.

Of the five fields, `M_c_form_consistent` holds automatically by
`M_c_pos`. The other four constrain the supplied values.
-/
structure H_RegimePartition
    (b : BHData) (p : ADWParams) (T_H0 : ℝ) (dT_dt_evap : ℝ) (delta : ℝ) : Prop where
  M_c_form_consistent          : 0 < M_c p
  T_H0_pos                     : 0 < T_H0
  evap_dT_dt_above             : b.M > M_c p → 0 < dT_dt_evap
  evap_dT_dt_below             : b.M < M_c p → dT_dt_evap < 0
  delta_consistent_with_ansatz : delta = (p.α_ADW - 1) * p.Λ_UV

/-! ## §7 — `regime_partition_criterion` (Wave 5 correctness-push) -/

/--
Conditional sign transport through the classifier. Both branch signs are
fields of `H_RegimePartition`; this theorem does not derive them. The
additive `regime_partition_profile_criterion` below instead derives local
slopes from an explicit mass derivative and affine nozzle profile.
-/
theorem regime_partition_criterion
    (b : BHData) (p : ADWParams) (T_H0 dT_dt_evap delta : ℝ)
    (H : H_RegimePartition b p T_H0 dT_dt_evap delta) :
    (classify b p = .Schwarzschild → 0 < dT_dt_evap) ∧
    (classify b p = .ADWExtremality → dT_dt_evap < 0) := by
  refine ⟨?_, ?_⟩
  · intro hcls
    rw [classify_Schwarzschild_iff] at hcls
    exact H.evap_dT_dt_above hcls
  · intro hcls
    rw [classify_ADWExtremality_iff] at hcls
    exact H.evap_dT_dt_below hcls

/-- Chain-rule heating on a positive mass profile that is locally losing mass. -/
theorem schwarzschild_profile_deriv
    {mass : ℝ → ℝ} {t dM : ℝ}
    (hmass : HasDerivAt mass dM t) (hM : 0 < mass t) (hdM : dM < 0) :
    HasDerivAt (fun s ↦ T_H_schwarzschild (mass s))
      (-(8 * Real.pi * dM) / (8 * Real.pi * mass t) ^ 2) t ∧
      0 < -(8 * Real.pi * dM) / (8 * Real.pi * mass t) ^ 2 := by
  have hπ : 0 < (8 : ℝ) * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hden : 0 < 8 * Real.pi * mass t := mul_pos hπ hM
  have hquot := (hasDerivAt_const t (1 : ℝ)).fun_div
    (hmass.const_mul (8 * Real.pi)) (ne_of_gt hden)
  refine ⟨?_, div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hπ hdM)) (pow_pos hden 2)⟩
  simpa only [T_H_schwarzschild, zero_mul, one_mul, zero_sub] using hquot

/-- Relative cooling rate in the leading-order nozzle solution. -/
noncomputable def balbinotRelativeCoolingRate (c κ A₀ ε : ℝ) : ℝ :=
  (563 : ℝ) / (720 * Real.pi) * ε * κ ^ 3 * c * A₀

/-- Balbinot et al. Eq. (8.4), in natural units, as a local affine profile. -/
noncomputable def balbinotAffine (c κ A₀ ε t : ℝ) : ℝ :=
  (c * κ / (2 * Real.pi)) *
    (1 - balbinotRelativeCoolingRate c κ A₀ ε * t)

/-- The exact positive cooling coefficient of the affine profile. -/
noncomputable def balbinotCoolingCoefficient (c κ A₀ ε : ℝ) : ℝ :=
  (c * κ / (2 * Real.pi)) * balbinotRelativeCoolingRate c κ A₀ ε

/-- Pointwise derivative of the affine formula. Physical use needs the local nozzle regime. -/
theorem balbinotAffine_deriv {c κ A₀ ε t : ℝ}
    (hc : 0 < c) (hκ : 0 < κ) (hA : 0 < A₀) (hε : 0 < ε) :
    HasDerivAt (balbinotAffine c κ A₀ ε) (-balbinotCoolingCoefficient c κ A₀ ε) t ∧
      -balbinotCoolingCoefficient c κ A₀ ε < 0 := by
  let a : ℝ := balbinotRelativeCoolingRate c κ A₀ ε
  let T₀ : ℝ := c * κ / (2 * Real.pi)
  have hlin := (hasDerivAt_id' (x := t)).const_mul a
  have haff := ((hasDerivAt_const t (1 : ℝ)).sub hlin).const_mul T₀
  refine ⟨?_, ?_⟩
  · change HasDerivAt (fun s : ℝ ↦ T₀ * (1 - a * s)) (-balbinotCoolingCoefficient c κ A₀ ε) t
    simpa only [balbinotCoolingCoefficient, a, T₀, Pi.sub_apply,
      mul_one, zero_sub, mul_neg] using haff
  · apply neg_lt_zero.mpr
    unfold balbinotCoolingCoefficient balbinotRelativeCoolingRate
    have hπ : 0 < Real.pi := Real.pi_pos
    positivity

/--
Derive the branch signs from separate local trajectory models. The
caller supplies the short-time budget for the affine nozzle profile.
The result controls that profile and preserves the equality boundary.

The heating branch links `mass t` to `b.M`. The nozzle parameters
`c κ A₀ ε` are independent inputs: nothing here ties them to `b.κ` or
`b.A`, and neither profile is identified with `b.T_H`. The affine
derivative and its sign hold for all positive parameters; the acoustic
hypothesis `hshort` is used for positivity of the truncated temperature
and is otherwise returned as the stated validity window.
-/
theorem regime_partition_profile_criterion
    (b : BHData) (p : ADWParams) (mass : ℝ → ℝ) (t dM c κ A₀ ε η : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (hA : 0 < A₀) (hε : 0 < ε)
    (hη : 0 < η ∧ η < 1)
    (hmass : b.M > M_c p → mass t = b.M ∧ HasDerivAt mass dM t ∧ dM < 0)
    (hshort : b.M < M_c p →
      0 ≤ t ∧ c * κ * t < η ∧ balbinotRelativeCoolingRate c κ A₀ ε * t < 1) :
    (classify b p = .Schwarzschild →
      HasDerivAt (fun s ↦ T_H_schwarzschild (mass s))
        (-(8 * Real.pi * dM) / (8 * Real.pi * mass t) ^ 2) t ∧
        0 < -(8 * Real.pi * dM) / (8 * Real.pi * mass t) ^ 2) ∧
    (classify b p = .ADWExtremality →
      (0 ≤ t ∧ c * κ * t < η ∧ 0 < η ∧ η < 1) ∧
      0 < balbinotAffine c κ A₀ ε t ∧
      HasDerivAt (balbinotAffine c κ A₀ ε) (-balbinotCoolingCoefficient c κ A₀ ε) t ∧
      -balbinotCoolingCoefficient c κ A₀ ε < 0) ∧
    (classify b p = .Boundary ↔ b.M = M_c p) := by
  refine ⟨?_, ?_, classify_Boundary_iff b p⟩
  · intro h
    rcases hmass ((classify_Schwarzschild_iff b p).mp h) with ⟨hlink, hderiv, hneg⟩
    have hpos : 0 < mass t := hlink.symm ▸ b.M_pos
    exact schwarzschild_profile_deriv hderiv hpos hneg
  · intro h
    obtain ⟨ht, hscale, hwindow⟩ := hshort ((classify_ADWExtremality_iff b p).mp h)
    have hT₀ : 0 < c * κ / (2 * Real.pi) :=
      div_pos (mul_pos hc hκ) (mul_pos (by norm_num) Real.pi_pos)
    have hT : 0 < balbinotAffine c κ A₀ ε t :=
      mul_pos hT₀ (sub_pos.mpr hwindow)
    exact ⟨⟨ht, hscale, hη.1, hη.2⟩, hT, balbinotAffine_deriv hc hκ hA hε⟩

/--
**Substantive corollary.** Under the tracked-hypothesis bundle, the
substrate-response coefficient `δ` is *non-zero* iff `α_ADW ≠ 1`
(i.e., away from the bare Sakharov–Adler limit). This is the
concrete falsifiability content of the deep-research §9 ansatz: a
measurement of `δ = 0` at `α_ADW ≠ 1` falsifies the ansatz.
-/
theorem delta_ADW_nonzero_iff_alpha_ADW_ne_one
    (b : BHData) (p : ADWParams) (T_H0 dT_dt_evap delta : ℝ)
    (H : H_RegimePartition b p T_H0 dT_dt_evap delta) :
    delta ≠ 0 ↔ p.α_ADW ≠ 1 := by
  rw [H.delta_consistent_with_ansatz]
  constructor
  · intro h hα
    apply h
    rw [hα]; ring
  · intro hα h
    apply hα
    have h1 : (p.α_ADW - 1) * p.Λ_UV = 0 := h
    rcases mul_eq_zero.mp h1 with h2 | h2
    · linarith
    · exact absurd h2 (ne_of_gt p.Λ_pos)

/-! ## §8 — `FourLaws_*` Prop bundles (one per regime)

**Post-Stage-13 strengthening note.** The original Wave 5 ship had
`FourLaws_*` bundles with five fields each, two of which (`zerothLaw_*`
and `thirdLaw_Israel_*`) were `True` placeholders. Stage 13 review
flagged this as a LeanProofSubstance BLOCKER: any Prop bundle with
`True` fields encodes no information in those slots. The post-rewrite
bundles ship three fields plus an explicit
disclosure that the zeroth- and third-law content is deferred to
Phase 6f.1+ (`Curvature.lean`, `ADMDecomposition.lean`) for proper
encoding. The deferred content is documented in the per-bundle
docstrings; users reading the Wave 5 bundle understand exactly what
is and isn't encoded.
-/

/--
**Schwarzschild-regime four-laws inputs (post-Stage-13 reduced bundle).**
Records three inputs motivated by the classical Bardeen–Carter–Hawking
laws; it does not state those laws. The first field holds automatically
by `G_N_emerg_eval_pos`:

- `firstLaw_smarr`: `0 < p.G_N_emerg_eval` — the first law's coupling
  `1/(8π G_N)` requires G_N > 0.
- `secondLaw_Schw`: `ADWSecondLaw b p entropy_div` — supplied
  nonnegative entropy divergence, motivated by Glorioso–Liu.
- `evap_dT_dt_positive`: `0 < dT_dt_value` — Hawking 1975 sign,
  during evaporation `dT_H/dt > 0` (heats as it evaporates).

**Deferred to Phase 6f+:**
- *zeroth law* (κ constant on horizon) — requires Killing-vector +
  horizon-generator infrastructure from `Curvature.lean` /
  `ADMDecomposition.lean`.
- *third law* (Israel strong form) — requires affine-time integral
  formalism from same Phase 6f infrastructure.
-/
structure FourLaws_Schwarzschild
    (b : BHData) (p : ADWParams) (dT_dt_value entropy_div : ℝ) : Prop where
  firstLaw_smarr                : 0 < p.G_N_emerg_eval
  secondLaw_Schw                : ADWSecondLaw b p entropy_div
  evap_dT_dt_positive           : 0 < dT_dt_value

/--
**Acoustic-regime four laws (post-Stage-13 reduced bundle).
`ADWExtremality` constructor name retained for backward bibliographic
continuity, but the post-rewrite physics interpretation is
acoustic per Balbinot 2005.** Three fields:

- `firstLaw_smarr_with_substrate`: `0 < p.G_N_emerg_eval ∧
  delta = (p.α_ADW - 1) * p.Λ_UV` — positivity of G_N and the ansatz
  value of `delta` (deep-research §9). No Smarr identity is stated.
- `secondLaw_ADWExt`: `ADWSecondLaw b p entropy_div` — supplied
  nonnegative entropy divergence, motivated by Glorioso–Liu.
- `evap_dT_dt_negative`: `dT_dt_value < 0` — supplied cooling sign,
  motivated by Balbinot 2005 Eq. Tsonic. Only the sign is recorded.

**Deferred to Phase 6f+:**
- *zeroth law* (κ constant on horizon) — same dependency as
  Schwarzschild-regime bundle.
- *third law* (Israel/Reall BPS-conditional) — Reall (arXiv:2410.11956)
  BPS local mass-charge inequality + Kehle–Unger (arXiv:2211.15742)
  charged-scalar caveat; both require classical-GR infrastructure to
  encode the affine-time approach quantitatively. The Balbinot 2005
  `t ~ 1/T³` extrapolation suggests the Israel strong form in the
  cooling regime but does not prove it.
-/
structure FourLaws_ADWExtremality
    (b : BHData) (p : ADWParams) (T_H0 delta dT_dt_value entropy_div : ℝ)
    : Prop where
  firstLaw_smarr_with_substrate : 0 < p.G_N_emerg_eval ∧
                                   delta = (p.α_ADW - 1) * p.Λ_UV
  secondLaw_ADWExt              : ADWSecondLaw b p entropy_div
  evap_dT_dt_negative           : dT_dt_value < 0

/-! ## §9 — Wave 5 gating theorem -/

/--
**Wave 5 gating theorem.** In the acoustic regime (formally
`.ADWExtremality`), carries a supplied `FourLaws_ADWExtremality` bundle
through the classifier and reads the negative evaporation sign from
`H_RegimePartition`.

This is conditional. The bundle `h_fl` and the partition hypothesis
`H_part` are both inputs, so the theorem does not establish that an
emergent black hole satisfies the four laws. The bundle records the
substrate-response first-law ansatz, a nonnegative entropy divergence
and the evaporation sign; the zeroth and third laws are not among its
fields. `regime_partition_profile_criterion` derives the cooling sign
for the local affine profile instead of assuming it.
-/
theorem four_laws_consistent_with_acoustic_regime
    (b : BHData) (p : ADWParams) (T_H0 dT_dt_evap delta entropy_div : ℝ)
    (H_part : H_RegimePartition b p T_H0 dT_dt_evap delta)
    (h_extr : classify b p = .ADWExtremality)
    (h_fl   : FourLaws_ADWExtremality b p T_H0 delta dT_dt_evap entropy_div) :
    FourLaws_ADWExtremality b p T_H0 delta dT_dt_evap entropy_div ∧
      dT_dt_evap < 0 := by
  rw [classify_ADWExtremality_iff] at h_extr
  refine ⟨h_fl, H_part.evap_dT_dt_below h_extr⟩

/-! ## §10 — Falsifier theorems

Four consistency checks. Falsifier 1 concerns the illustrative
exponential, falsifier 2 the heating sign supplied by `H_RegimePartition`,
falsifier 3 two incompatible approach-time predicates, and falsifier 4 the
project's own `δ_ADW` ansatz. None tests Balbinot Eq. (Tsonic) directly.
-/

/--
**Falsifier 1 — decay form of the illustrative exponential.**
A candidate `T_H_alt` that matches `T_H_acoustic_evolution` at `t₁` and
does not decrease between `t₁` and `t₂` must differ from it at `t₂`.

The proof uses `T_H_acoustic_evolution_strict_decreasing`. It concerns
only the illustrative exponential and does not test Balbinot 2005
Eq. (Tsonic).
-/
theorem falsifier_acoustic_decay_form
    {T_H0 τ_cool : ℝ} (hT0 : 0 < T_H0) (hτ : 0 < τ_cool)
    (T_H_alt : ℝ → ℝ) {t₁ t₂ : ℝ} (h_t : t₁ < t₂)
    (h_match_t1 : T_H_alt t₁ = T_H_acoustic_evolution T_H0 τ_cool t₁)
    (h_alt_nondec : T_H_alt t₁ ≤ T_H_alt t₂) :
    -- A candidate that matches the exponential at t₁ and fails to
    -- decrease by t₂ must disagree with the exponential at t₂.
    T_H_alt t₂ ≠ T_H_acoustic_evolution T_H0 τ_cool t₂ := by
  intro h_eq_t2
  -- exponential at t₂ < exponential at t₁ (strict decrease)
  have h_dec : T_H_acoustic_evolution T_H0 τ_cool t₂
              < T_H_acoustic_evolution T_H0 τ_cool t₁ :=
    T_H_acoustic_evolution_strict_decreasing hT0 hτ h_t
  -- Substitute candidate matches at both endpoints
  rw [h_eq_t2] at h_alt_nondec
  rw [h_match_t1] at h_alt_nondec
  -- h_alt_nondec : exponential(t₁) ≤ exponential(t₂)
  -- h_dec       : exponential(t₂) < exponential(t₁)
  linarith

/--
**Falsifier 2 — Schwarzschild-heating sign falsifier (post-Stage-13
strengthened).** The Schwarzschild regime predicts `dT_H/dt > 0` during
evaporation (T_H ∝ 1/M, dM/dt < 0). Given an `H_RegimePartition`
hypothesis bundle and a Schwarzschild-regime classification, an
observed non-positive `dT_dt_evap` is inconsistent with the bundle's
`evap_dT_dt_above` field.

This is non-tautological: the proof uses BOTH the regime classification
(via `classify_Schwarzschild_iff`) and the bundle's sign-claim field
to derive a contradiction with the observation.
-/
theorem falsifier_schwarzschild_heating
    (b : BHData) (p : ADWParams) (T_H0 dT_dt_evap delta : ℝ)
    (H : H_RegimePartition b p T_H0 dT_dt_evap delta)
    (h_Schw : classify b p = .Schwarzschild)
    (h_observed_nonpos : dT_dt_evap ≤ 0) :
    -- Contradiction: bundle says dT/dt > 0 in Schwarzschild regime,
    -- observation says dT/dt ≤ 0.
    False := by
  rw [classify_Schwarzschild_iff] at h_Schw
  have h_pos : 0 < dT_dt_evap := H.evap_dT_dt_above h_Schw
  linarith

/--
**Falsifier 3 — Third-law-form falsifier (post-Stage-13 strengthened).**
Balbinot 2005's extrapolation `t ~ 1/T³` motivates the Israel strong
form: the approach time `τ_approach(ε)` to reach `T_H = ε` is unbounded
as `ε → 0`. Kehle–Unger (arXiv:2211.15742) motivates the opposite
predicate: `τ_approach` is bounded above by some `τ_max` for all small
enough ε. Both predicates are hypotheses here; neither is derived.

A theory cannot satisfy both: this falsifier proves the contradiction.
The Israel-strong predicate is the strong form (uniformly unbounded
on a tail of small ε); the Kehle–Unger predicate is the bounded form.

**Proof.** Uses `min ε₀ ε_th` to pick a concrete ε where both
predicates apply, then derives a contradiction from the two bounds.
-/
theorem falsifier_third_law_form
    (τ_approach : ℝ → ℝ)
    (h_israel_strong :
      ∀ τ_max : ℝ, ∃ ε_th : ℝ, 0 < ε_th ∧
        ∀ ε, 0 < ε → ε ≤ ε_th → τ_max < τ_approach ε)
    (h_kehle_unger_bounded :
      ∃ τ_max ε₀ : ℝ, 0 < ε₀ ∧
        ∀ ε, 0 < ε → ε ≤ ε₀ → τ_approach ε ≤ τ_max) :
    False := by
  obtain ⟨τ_max, ε₀, hε₀_pos, hKU⟩ := h_kehle_unger_bounded
  obtain ⟨ε_th, hε_th_pos, hIsrael⟩ := h_israel_strong τ_max
  set ε := min ε₀ ε_th with hε_def
  have hε_pos : 0 < ε := lt_min hε₀_pos hε_th_pos
  have hε_le_ε₀ : ε ≤ ε₀ := min_le_left _ _
  have hε_le_ε_th : ε ≤ ε_th := min_le_right _ _
  have hKU_at_ε : τ_approach ε ≤ τ_max := hKU ε hε_pos hε_le_ε₀
  have hIsrael_at_ε : τ_max < τ_approach ε := hIsrael ε hε_pos hε_le_ε_th
  linarith

/--
**Falsifier 4 — α_ADW dependence of substrate-response falsifier
(post-Stage-13 renamed; previously `falsifier_chi_vest_dependence`,
which had a name/content mismatch — the Wave-5 §9 ansatz depends on
α_ADW and Λ_UV, NOT directly on χ_vest).**

The Wave 5 deep-research ansatz `δ_ADW = (α_ADW − 1) · Λ_UV` vanishes
in the bare Sakharov–Adler limit `α_ADW = 1` and is positive for
`α_ADW > 1`. A measurement of opposite sign falsifies this ansatz.

**Anti-pattern audit.** Encodes a sign-prediction whose falsification
rules out a specific functional form. Non-trivial because the
conclusion `0 < (α_ADW - 1) · Λ_UV` requires both `α_ADW > 1` and
`Λ_UV > 0` (the latter from the substrate's `Λ_pos` field, not
from the function's structure alone).
-/
theorem falsifier_alpha_ADW_dependence
    (p : ADWParams) (h_alpha_above_one : 1 < p.α_ADW) :
    0 < (p.α_ADW - 1) * p.Λ_UV := by
  have h1 : 0 < p.α_ADW - 1 := by linarith
  exact mul_pos h1 p.Λ_pos

/-! ## §11 — Bridges to Waves 1 and 3 -/

/--
**Wave 1 bridge.** Both `FourLaws_*` bundles record positivity of Wave
1's `LinearizedEFE.G_N_emerg` at the substrate parameters. This theorem
proves that positivity for every `ADWParams`, in either regime.
-/
theorem wave1_bridge_G_N_emerg_pos
    (_b : BHData) (p : ADWParams) :
    0 < p.G_N_emerg_eval :=
  p.G_N_emerg_eval_pos

/--
**Wave 3 bridge — positive Kaul–Majumdar entropy at one area.** Wave 3's
`kaulMajumdarS` is positive at the area `A = 4 · G_N · exp(2)`, where it
equals `exp(2) − 3` (the anchor of `kaulMajumdar_S_pos_at_e_squared`).

The statement contains no temperature and no regime. Reading it as weak
Nernst preserved and strong Nernst violated is an interpretation that
assumes this area is the `T = 0` state of the acoustic regime.

This bridge actually calls `kaulMajumdarS` (Wave 3 import), not a
generic positivity placeholder. It closes the Stage-13 BLOCKER that
flagged the previous version as a "phantom bridge" (claimed Wave 3
linkage in prose without actual Wave 3 import).
-/
theorem wave3_bridge_kaul_majumdar_at_e_squared_anchor
    (G_N : ℝ) (hG : 0 < G_N) :
    0 < SKEFTHawking.BHEntropyMicroscopic.kaulMajumdarS
            (4 * G_N * Real.exp 2) G_N 0 ∧
    SKEFTHawking.BHEntropyMicroscopic.kaulMajumdarS
            (4 * G_N * Real.exp 2) G_N 0 ≠ 0 := by
  have h_pos := SKEFTHawking.BHEntropyMicroscopic.kaulMajumdar_S_pos_at_e_squared G_N hG
  exact ⟨h_pos, ne_of_gt h_pos⟩

-- Note: the previous tautological theorem
-- `wave3_bridge_weak_nernst_holds_strong_nernst_violated` was retired
-- in the post-Stage-13 strengthening pass.
-- `wave3_bridge_kaul_majumdar_at_e_squared_anchor` above imports
-- `SKEFTHawking.BHEntropyMicroscopic` and calls `kaulMajumdarS` at the
-- SU(2)_k anchor area. It proves positivity there, not a Nernst law.

/-! ## §12 — Module summary -/

/--
**Wave 5 module summary marker.** This module records conditional
four-laws bundles and a regime partition for emergent-gravity ADW black
holes, and derives local temperature slopes from explicit profiles. The
physical laws themselves remain open. Anchors:

- **Balbinot 2005** (gr-qc/0405098, PRD 71, 064019) for the acoustic
  cooling regime (`b.M < M_c`): `dT_H/dt < 0` from the local affine
  nozzle profile. Approach to extremality at infinite time is the
  paper's extrapolation and is not proved here.
- **Hawking 1975** (CMP 43, 199) for the Schwarzschild heating regime
  (`b.M > M_c`): `dT_H/dt > 0`, finite t-evap, classical T_H = ℏ/(8πM).
- **Glorioso–Liu 2017** (arXiv:1612.07705 §III.B) for the local
  SK-EFT second law in the derivative expansion.
- **Project-original** `M_c = (N_f · Λ_UV)/(12π · α_ADW)` ansatz (Wave 5
  deep-research §3 dimensional analysis) is a definition motivated by
  that analysis, not a derived result.

Theorem roster: `ADWParams.G_N_emerg_eval_pos`, `M_c_pos`, the critical-mass
identities `G_N_sakharov_mul_M_c_eq_inv_alpha_cutoff`,
`G_N_emerg_eval_mul_M_c_eq_inv_cutoff` and
`bare_mul_M_c_eq_emerg_mul_M_c_iff`, `classify_*_iff` (3),
`T_H_acoustic_evolution_*` (3), `T_H_schwarzschild_*` (2),
`regime_partition_criterion`, `schwarzschild_profile_deriv`,
`balbinotAffine_deriv`, `regime_partition_profile_criterion`,
`delta_ADW_nonzero_iff_alpha_ADW_ne_one`,
`four_laws_consistent_with_acoustic_regime`, 4 falsifiers and
2 cross-wave bridges.

**Zero new axioms**: `#print axioms` on `regime_partition_criterion` and
`regime_partition_profile_criterion` reports only `propext`,
`Classical.choice` and `Quot.sound`.
-/
theorem _wave5_module_summary_marker : True := trivial

end SKEFTHawking.BHThermodynamicsFourLaws
