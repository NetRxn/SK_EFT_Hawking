# Phase 5w: sonic horizons in the electron fluid of graphene

**Status.** The metric, the damping and the temperature of the outgoing sound are settled. Prediction of a noise signal at
the Hawking temperature is withdrawn (#767). Texts: letter E2, Sec. VI of D1, `papers/paper16_graphene_sk_eft`.

**Experiment.** Geurs *et al.*, arXiv:2509.16321: an electron fluid in bilayer graphene flows through a de Laval nozzle
faster than its sound and forms a shock. The paper estimates a Hawking temperature of about 0.5 K. The electrons are at
about 150 K at high bias.

## What holds

| Statement | Where |
|---|---|
| A Dirac fluid is relativistic with the limiting speed v_F. The horizon lies at v = c_s = v_F/√2, and the surface gravity is `2 abs(dv/dx)`. | Lean `RelativisticAcousticMetric`, `formulas.dirac_fluid_metric`, `dirac_fluid_surface_gravity` |
| Bilayer graphene at finite density has a parabolic band. Its fluid is nonrelativistic, and the surface gravity is `abs(d(v - c_s)/dx)`. | Lean `AcousticMetric` |
| The outgoing sound has at least the temperature T_f = T_e √(νκ/(2πc_s²)). | Lean `HotDampedHorizon`, `src/graphene/horizon_noise.py` |
| In a degenerate liquid T_f = √(a T_H T_F/2), without T_e. For the published device this is about 10 K. | `horizon_noise.py`, `papers/E2/tables.py` |
| A viscous fluid shows its Hawking temperature only for a collision time below 0.28 ħ/(k_B T). | E2 |
| A conformal charged fluid in two dimensions has two coefficients at first order, η and σ_Q. σ_Q does not damp sound without long-range fields. | Lean `DiracFluidSK`, `src/graphene/transport_counting.py` |
| The ratio of charge and heat transport departs from the Wiedemann-Franz law near neutrality. | `transport_counting.wiedemann_franz_lorenz_ratio` |

## Dead routes

- **Do not use `DiracFluidMetric.diracFluidMetric` for a Dirac fluid.** It is the metric of a nonrelativistic fluid with
  c_s = v_F/√2 in units with v_F = 1 (#776). Results for the 1+1D condensate do not transfer to a neutral Dirac fluid
  under c_s → v_F/√2.
- **Do not predict current noise from an occupation at T_H.** The fluid is hotter than the horizon, and its noise sets the
  temperature of the outgoing sound (#767).
- **Do not use a noise floor δ_diss at zero temperature.** It is symmetrized vacuum noise and not a number of quanta (#720).

## Waves

| Wave | Content | Result |
|---|---|---|
| 1 | Deep research | `Lit-Search/Phase-5w/` |
| 2 | Metric | `DiracFluidMetric.lean`, replaced by `RelativisticAcousticMetric.lean` |
| 3 | Hawking temperature | `GrapheneHawking.lean`. The device values are the estimate of Geurs *et al.* |
| 4 | Noise | withdrawn, replaced by `HotDampedHorizon.lean` and `horizon_noise.py` |
| 5–7 | Transport coefficients, fluctuation-dissipation relation, viscosity bound | `DiracFluidSK.lean`, `transport_counting.py` |
| 8 | Comparison of platforms | D1, Secs. V to VII |
| 9 | Paper 16 | short paper on the horizon of an electron fluid |
| 10 | Noise formula, quasi-one-dimensional bound | `GrapheneNoiseFormula.lean`, `GrapheneSingleModeNoise.lean`, `QuasiOneDReduction.lean` |

## Open

- Coupling of sound to a current or voltage probe. No value for a device is known here.
- A nozzle in which friction is slower than the surface gravity. The published device has a friction rate of several κ.
- Noise as a signal of the horizon: the drop from (1-M)T_e to T_H + T_f, and correlations across the horizon
  (Moors *et al.*, arXiv:1905.01247).

---

## Cross-References to Existing Deep Research

The following deep research files from earlier phases contain directly applicable content for Phase 5w. Agents must read the relevant files before working on the corresponding wave.

### HIGH relevance

| Deep Research File | Phase 5w Waves | Key Content |
|---|---|---|
| `Lit-Search/Phase-2/Dynamical KMS symmetry and the fluctuation-dissipation relation in Schwinger-Keldysh EFT.md` | W5, W6 | CGL transformation in r-a basis is **dimension-independent**. FDR at quadratic level: K_N(ω,k) = [K_R(ω,k) − K_R(−ω,k)]/(β₀ω). Transport coefficient pairing: γ₁ = β₀·i₁. SymPy algorithm for imposing KMS constraint. All extends directly to 2+1D charged fluid. |
| `Lit-Search/Phase-3/WKB connection formulas for dissipative analog Hawking radiation- a gap analysis.md` | W3, W4 | Five-step WKB methodology. Complex turning point: d⁴w/dz⁴ + (z + iδ̃)d²w/dz² + λdw/dz = 0. Modified Bogoliubov: \|β_ω\|² ≈ exp(−2πω/κ) × exp(−2πΓ_H/(κ²c_s)·ω). Unitarity: \|α_k\|² − \|β_k\|² = 1 − δ_k. **Directly applicable** to quasi-1D graphene; 2+1D generalization adds off-diagonal metric components and transverse mode coupling. |
| `Lit-Search/Phase-1-and-Background/Tier-1/EFT corrections to acoustic Hawking radiation in BEC analog gravity.md` | W3, W4 | **Explicitly identifies the dissipative-EFT gap that Phase 5w fills.** No SK-EFT calculation of dissipative T_H modifications existed as of Phase 1 scoping. Also: dispersive correction hierarchy δT/T_H ~ O((ξ/λ_H)²), broadened horizon scale d_br. Subluminal dispersion (graphene) makes these bounds **more robust** than superluminal (BEC). |

### MEDIUM-HIGH relevance

| Deep Research File | Phase 5w Waves | Key Content |
|---|---|---|
| `Lit-Search/Phase-4/From string-nets to fracton hydrodynamics- the coarse-graining chain.md` | W5 | Glorioso-Huang-Lucas SK-EFT for multipole conservation. **Key finding for W5:** "No simple counting formula analogous to count(N) = floor((N+1)/2) + 1 exists [in higher D] because the transport tensor carries two types of indices." Must enumerate tensor structures per BRSSS. CGL/FDR pairing at each order: dissipative terms at derivative order 2n+1 paired with noise at order 2n. |
| `Lit-Search/Phase-5/Extending Schwinger-Keldysh EFT to driven-dissipative polariton condensates.md` | W3 | T_H = ℏκ/(2πk_B) **survives non-equilibrium** (kinematic effect). Three caveats on temperature (hydrodynamic approx, mass gap, spatial attenuation). **Key difference for graphene:** KMS is restored microscopically by e-e scattering in the hydrodynamic window, unlike polaritons where KMS is macroscopically broken. Degeneracy-breaking strategies not needed for graphene. |

### MEDIUM relevance

| Deep Research File | Phase 5w Waves | Key Content |
|---|---|---|
| `Lit-Search/Phase-1-and-Background/Tier-2/Non-Abelian gauge structure is universally erased by hydrodynamization.md` | W5, W6 | U(1) charge symmetry **survives** hydrodynamization (1-form Goldstone). Validates treating σ_Q as independent transport coefficient. Charge/heat decoupling in WF violation has firm theoretical grounding. |
| `Lit-Search/Phase-5a/The Onsager algebra- from lattice integrability to chiral fermions and fusion categories.md` | W6 | Algebraic framework for Onsager relations. Dolan-Grady presentation fits Mathlib Lie algebra infrastructure. Phase 5w W6 uses only linear Onsager reciprocal-relation symmetry, not the full algebra. |
| `Lit-Search/Phase-5/Walker-Wang finite-temperature η:s simulation- technical scoping assessment.md` | W7 | Transport coefficient extraction from MC: 50-100% systematic uncertainty on η/s. Analytical SK-EFT predictions (Phase 5w) bypass the analytic-continuation problem entirely. |

---

## Identified Research Gaps (requiring new deep research or targeted investigation)

1. **Complex turning-point WKB for 2+1D Dirac fluid** — Phase-3 covers 1+1D Belgiorno-Cacciatori-Trevisan 4th-order ODE. Phase 5w needs adaptation to 2+1D flows with off-diagonal metric. The quasi-1D block-diag reduces this to the known case, but transverse greybody factors require the full 2+1D Laplacian structure. *Addressed in W4; may need targeted deep research if quasi-1D approximation proves insufficient.*

2. **Onsager reciprocal relations in Lean 4** — No formalization exists in any proof assistant. Phase 5w W6 would be the first. The Phase-5a Onsager algebra infrastructure provides the algebraic foundation. *Highest-risk Lean target; fallback is Python+paper without Lean WF module.*

3. **SK-EFT dissipative corrections to T_H** — Phase-1 explicitly identifies this as a major open problem. For condensates see D1 and papers 1, 2 and 4. In the electron fluid the noise of the fluid is much larger than a shift of T_H (#767).

4. **Transport counting for 2+1D charged conformal fluids (explicit enumeration)** — Phase-4 establishes no closed-form formula exists. Must follow BRSSS classification. *W5 deliverable; may need targeted deep research on Diles et al. (JHEP 2020) third-order structures.*

5. **WF violation at second order in SK-EFT** — No published calculation of how CGL constraints modify L = κ/(σT) beyond leading-order hydrodynamics. *W6 deliverable; novel theoretical result if achieved.*

6. **Graphene-specific backreaction** — Phase-1 shows acoustic holes cool as they radiate (BEC). Graphene dissipation channels energy to the electron-phonon bath, giving a qualitatively different steady-state. *Deferred to post-W4 extension.*

---

## Collaboration Strategy (from deep research §6)

### Tier 1 — Immediate outreach

| Group | Why | Action |
|---|---|---|
| **Dean/Lucas/Hone (Columbia + CU Boulder)** | Lucas co-authored SK-EFT papers with Glorioso AND the Dean nozzle paper. The bridge already exists. Geurs described the nozzle as enabling ability to "mimic a black hole" (Feb 2026 Columbia SPS talk). | Topic: the noise of the electrons hides T_H (E2), and what the nozzle can still show. **HIGHEST PRIORITY.** |
| **Philip Kim / Amir Yacoby (Harvard)** | Kim's Johnson noise thermometer: 5.5 mK sensitivity, 120-250 MHz bandwidth. Yacoby's NV magnetometry images flow fields. Together they can detect thermal Hawking signatures while imaging the flow. | Propose measurement protocol for S_I(ω) near sonic point. |
| **Denis Bandurin (NUS Singapore)** | Pioneer of constriction-flow experiments. New lab offers flexibility. | Propose bilayer nozzle geometry optimized for c_s crossing. |

### Tier 2 — Strong complementary

| Group | Connection |
|---|---|
| **Majumdar/Ghosh/Mukerjee (IISc)** | σ_Q and WF data as SK-EFT inputs. Transport measurement partners. |
| **Geim/Ponomarenko (Manchester)** | World's best graphene fabrication. Can produce any nozzle geometry. |
| **Weinfurtner (Nottingham → Manchester 2026)** | Analog gravity expertise + Manchester connection. |
| **Sorbonne (Jacquet/Bramati)** | Polariton analog gravity — existing SK-EFT polariton predictions connect. |

### Tier 3 — Key theorists

| Theorist | Relation to Phase 5w |
|---|---|
| **Andrew Lucas (CU Boulder)** | Natural collaborator — SK-EFT + Dirac fluid. Very high. |
| **Paolo Glorioso (MIT)** | Co-creator of CGL framework. Endorsement value. |
| **Subir Sachdev (Harvard)** | Central figure in graphene quantum critical transport. Complementary approach. |
| **Pavel Kovtun (U Victoria)** | SK-EFT formal properties — ideal Lean verification targets. |
| **Alfredo Iorio (Prague)** | Pioneer of graphene-as-analog-gravity (geometric approach, complementary to hydrodynamic). |
| **Dam Thanh Son (Chicago)** | Hydrodynamic EFT pioneer, KSS bound co-author. Advisory role. |

**Funding note (§6):** No existing grants for "analog Hawking radiation in graphene" — the field is pre-competitive. Opportunity for KITP workshop proposal.

---

## Key References (from deep research §7, abridged — see full bibliography there)

**Experimental cornerstones:**
- Geurs et al. arXiv:2509.16321 (2025) — electronic de Laval nozzle, supersonic flow, sonic horizon
- Majumdar et al. arXiv:2501.03193 (2025) — σ_Q ≈ 4e²/h, >200× WF violation, η/s ~ 4× KSS
- Zhao et al. Nature 614, 688 (2023) — first measurement of c_s = v_F/√2

**Theoretical foundations:**
- Crossley/Glorioso/Liu arXiv:1511.03646 (2017) — CGL SK-EFT framework
- Lucas/Fong arXiv:1710.08425 (2018) — comprehensive Dirac fluid hydrodynamics review
- Baier et al. arXiv:0712.2451 (2008) — BRSSS second-order conformal hydrodynamics
- Bilić gr-qc/9908002 (1999) — relativistic acoustic geometry

**Analog gravity in graphene:**
- Iorio/Lambiase arXiv:1108.2340 (2012) — Hawking-Unruh on graphene (geometric approach)
- Morresi et al. arXiv:1907.08960 (2020) — tight-binding simulation, T_H ~ tens of K



#### JR NOTE:
⏺ Roadmap and working doc are set. Here's where things stand:

  Wave 10c — Ready for Execution

  Roadmap updated with the full implementation plan: 5 theorems + 2 tracked hypotheses, 0 sorry target,
  deep research results integrated, Lean dev protocol referenced.

  Working doc created at temporary/working-docs/phase5w_quasi1D_proof_state.md with:
  - Blueprint for each theorem (statement, proof sketch, risk level, Mathlib deps)
  - Two tracked hypotheses following CenterFunctor pattern
  - Explicit "disproved approaches" section (so no one re-explores the Γ→0 dead end)
  - 4-phase development plan per the Lean optimization protocol

  The implementation scope:
  1. Python: add Γ₀ formula + frequency-dependent Γ(ω) to formulas.py, update wkb_spectrum.py
  2. Lean: QuasiOneDReduction.lean (5 thms, 2 tracked hypotheses, 0 sorry)
  3. Paper 16: "Γ=1 upper bound" → "Γ ≈ 0.99994, bounded to 1.8%"
  4. Figures: regenerate with realistic Γ(ω)
  5. Adversarial re-review
