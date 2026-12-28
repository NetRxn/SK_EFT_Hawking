# Bundle D12 — Change Log

_Initial bookkeeping created 2026-07-30T21:42:57Z by `scripts/bundle_source_manifest.py`. Append history accumulates as `scripts/bundle_append.py` invocations land._

## 2026-07-30 — Lift-section from `D12_initial_draft` (§1)

- Source title: Kernel-Verified Detector & Readout Metrology
- Lift action: Lift-section
- Insertion point: §1
- Stage-13 redo required: yes
- Notes: Sourceless synthesis: substrate is 13 Lean modules across Phases 6EA (Poisson/Gaussian discrimination floors, shot noise), 6EB (ENBW/NEP/matched-filter floors), 6EC (electrothermal detector physics), 6EE (two-level control + composite readout ceilings); no per-paper-draft sources. First content-lift of the 2026-07-27-authorized D12 bundle.

- 2026-08-01 — **REVISION** required by completion of Phases 6EA–6EE (all closed 2026-08-01).
  D.3 branch per `LATE_PHASE6_ABSORPTION_PROTOCOL.md`. The bundle was drafted 2026-07-30 while
  its source phases were still in flight, so each subsequent wave arrived as a late absorption
  and triggered a mandatory Stage-F re-review. With Stage A now satisfiable for every source,
  the bundle is re-lifted once from complete sources.
  Structural: two-layer posture + rational-enclosure technique promoted from an intro paragraph
  to §2; refutations returned to §3/§4/§5 rather than headlining the paper; §1 gains the
  stack-position and roadmap; composite ceilings consolidated into a new §7 from subsections
  previously split across §5 and §6. Scope: the Poisson floor is recorded as the classical
  Le Cam two-point bound at Poisson (Fuchs–van de Graaf 1999); novelty scoped to the
  kernel-verified statement and framing. Stage-F re-review required.

- 2026-12-27 — **REVISION** of the Johnson-noise passage (§Electrothermal, Fig. 3, §Composite; issue #528).
  The Johnson noise of the bias circuit is stated separately for its two resistances. The detector's
  own noise has current transfer 1/(1+ℒ) and needs no input-referred correction; the factor |1−ℒ|
  applies to a series load resistor. The composed floor names the detector's own channel, a third
  channel carries the load, and the direction in which the attribution moves the error floor is
  stated for each range of loop gain: down for ℒ > 2 or ℒ < 0, up for 0 < ℒ < 2, no change for the
  phonon-only floor. No printed numeral changes: the 22/25 and 1/2 ceilings are conditional on the
  matched budget. Citations deHaan2025 and DeLucia2024 added. Stage 9, 10 and 13 redo required.

- 2026-12-27 — **REVISION** Source, scope and claim corrections on top of PR 537 (issues 426, 528, 529).
  - Sources. Loop gain now cites Irwin--Hilton Eq. (13), read in full. The link factor cites McCammon Eqs. (18)--(19) and Irwin--Hilton Eq. (93) and the text after Eq. (70). Load and detector Johnson noise cite Irwin--Hilton Eqs. (90) and (92). The discussion of how Mather's 30% figure is to be read is removed. The TestingLowerBounds paragraph states what its documentation contains.
  - Library statements moved to Lean v4.36.0, Mathlib fc4f59e5, PhysLib 75b21373. Mathlib's total-variation distance and Bayes-risk data processing are listed as present. No priority claim remains; Statlib, the Isabelle AFP and infotheo are named as not surveyed.
  - Abstract and text no longer say that published criteria are wrong. The matched-filter equality condition is a strictly positive multiple of the template.
  - The bright-baseline example states its false-alarm rate (99.3%) and average error (0.497).
  - Gordon and Birnbaum tail bounds are attributed separately (Duembgen, arXiv:1012.2063).
  - Electrothermal scope: the noise results use the model without inductance; low-frequency noise values; undefined input-referred noise at zero loop gain.
  - Each composed floor is listed with the Johnson sources it contains.
  - The relaxation hypothesis is stated and restricted to time before signal is recorded, with the 88 ns readout of Walter et al. as the example that violates the other reading.
  - The rotating-wave section states that its norm constants are caller-supplied for a transverse drive, that it is an upper bound only, and that no ceiling uses it.
  - Budget-2 theorems are no longer described as showing that their hypotheses can hold.
  - Citations removed: Irwin1995, DeLucia2024, Kailath1967, LeCam1986, Gabor1946, BlochSiegert1940. Added: McCammon2005, Tsang2021, Duembgen2010, Tsujino2010, Walter2017, Gambetta2007.
  - Open: Tsang2021, Duembgen2010, Tsujino2010, WangRenner2012 and Swordy2026 are not yet in `CITATION_REGISTRY` and have no filed source; new decimals in the text are typed by hand and need generated tables.
  - Photon counting: the miss bound at a given false-alarm probability, its attainment and the relative-entropy bound are now cited as theorems (`Detection/PoissonFalseAlarm`); the abstract and conclusion state the bound that holds, not only the one that fails.
  - Electrothermal: floors at general link factor and the attainment theorem (`Electrothermal/GeneralLinkFloors`) show that the hypotheses hold together and that the floor is attained. Needs PR 583.
  - Citation added: WangRenner2012.
  - Stability with inductance, series resistance and current sensitivity is now a theorem (`Electrothermal/InductiveStability`).
  - Figures. Figure 1 is redrawn: miss probability against false-alarm probability with the optimal rule and both proved floors, and average error at a bright background. Labels in figures 2 and 3 are revised. `poisson_miss_floor` and `poisson_miss_floor_relative_entropy` are added to `formulas.py`.
  - Energy resolution: new subsection with the limit for frequency-dependent noise (`Detection/ColoredMatchedFilter`, `Electrothermal/EnergyResolution`) and a comparison with three published optical sensors. Values come from `tables.py`. Citation added: Swordy2026.
  - Independent referee reading applied. The rotating-wave section is removed because no other result uses it; its Lean modules and formulas are unchanged. The relaxation crossover is given for both forms of the floor. Ratios to the proved and to the quoted noise factor are stated separately. The placeholder for an unproduced figure is removed.
  - Figure 4 added: the energy-resolution limit on one dimensionless curve with the three sensors.

## 2026-12-28 — Deregister-lean-modules

- Modules deregistered: `Control.BanachAveraging`, `Control.DriveCalibration`, `Control.RotatingWave`
- Stage-13 redo required: no (no content changed — this records a dependency the
  draft already does not have)
- Rationale: The rotating-wave section was cut, because no other result of the paper uses it. The Lean modules stay in the library.

## 2026-12-28: Apex list and citations brought in line with the draft

- Apex claims reworded to match the theorem statements. `rwa_propagator_difference_bound_physical`,
  `darkBaseline_zeroFalseAlarm_load_bearing` and `absLoopGain_criterion_unsound` are replaced by
  `poisson_miss_ge`, `inductive_stable_iff`, `magnitudeOnly_criterion_unsound` and
  `energy_resolution_floor`.
- Six citations registered with their filed sources.

## 2026-12-28 — Major revision of the text

- Target venue: Journal of Automated Reasoning. New title. Class `article` in place of `revtex4-2`.
- Lead result: `P_e = p/2 + (1 - p) P_det` for decay before any signal is recorded, with `P_det >= Q(E / (2 sigma_E))` (`avgError_decayedLaw`, `pulse_decision_floor`, `decayed_pulse_decision_floor`). At `p/2 = Q(1)` the average error is 0.267; the larger single term is 0.159.
- The ceilings that take the larger of two floors assume `p <= e1`. The text gives the exact condition (`decay_le_decayedMiss_iff`) and does not use them.
- Main chain: frequency-dependent noise and the spectrum of the thermal sensor. White noise is a special case.
- Resolution limit: closed form in device parameters, and the form with load noise, which is Irwin--Hilton Eq. (99) at unit noise factor as a variance.
- All modelling hypotheses are listed in one section, and the unproved statements in another.
- Corrected attribution: the noise factor `1 + 2 beta` belongs to the quadratic approximation of Irwin and Hilton, and `1` to the linear one. The resolution limit is theirs; the paper adds the formal proof.
- Photon counting is a short section. The average error is compared with `exp(-(N_a - N_b))/2`; the crossover at `N_b = 50` is `N_a = 50.70` (51.40 for the expression without the factor), and the ratio at (50, 60) is 6984 (3491.96).
- New table: decision energies, load contribution and linear range of the three published sensors. The photon energy is 0.42 to 0.60 of the linear range.
- Removed from the text: noise-equivalent-power algebra, shot noise, the quantum consistency statements, the numerical ceilings at a given matched budget, and the figure on noise bandwidth and tail bounds.
- Figures: new `d12_fig5_decay_and_noise`; panel (B) of `d12_fig1_poisson_floor_vs_folklore` uses the factor one half.
- Independent reading applied: the floors now also start from the circuit and heat-balance equations (`InputReferred.energy_resolution_floor`, `InputReferred.readout_error_floor`, `exists_inputReferred`); the error budget of Walter et al. at 56 ns is stated; the optical example is tied to qubits that emit optical photons, with the number for a 5 GHz qubit; thermal readout of superconducting qubits is cited; the conditions of two stability statements are complete; size, reusable parts and obstacles of the formalization are described.
- Citations: published title of Walter2017; Lean4 and Mathlib added.
- Added: the combined floor with load noise (`decayed_pulse_decision_floor_with_load`, `ETFModel.readout_error_floor`) and its attainment for an instantaneous deposit (`decayed_deposit_floor_attained_with_load`).

## 2026-12-28 — Revision (bookkeeping)

- Source: (none — bookkeeping event)
- Lift action: Revision
- Insertion point: (n/a)
- Stage-13 redo required: no
- Notes: Major revision of the text on 2026-12-28; registers the modules whose theorems the revised text cites. The content change is recorded in the change log entry of the same date.

## 2026-12-28 — Deregister-lean-modules

- Modules deregistered: `Detection.ShotNoise`
- Stage-13 redo required: no (no content changed — this records a dependency the
  draft already does not have)
- Rationale: The revised text no longer uses shot-noise statements.

## 2026-12-28 — Deregister-lean-modules

- Modules deregistered: `Detection.NEPAlgebra`
- Stage-13 redo required: no (no content changed — this records a dependency the
  draft already does not have)
- Rationale: The revised text no longer uses the noise-equivalent-power algebra.
