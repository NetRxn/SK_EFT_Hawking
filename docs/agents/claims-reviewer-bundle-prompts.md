# Per-bundle review guide

**This guide says what to examine and where the truth is recorded. It never says what the
answer is.** A result written here would be compared with the draft in place of the proof, so
the next correction to the proof would be reported as an error in the paper. Read every answer
at review time, from the sources in § Where the truth lives.

Read by `skeft-qa:claims-reviewer` and `skeft-qa:figure-reviewer` under a `bundle_target`, and
listed in the Stage-13 brief from `scripts/review_runner.py`. `docs/PAPER_STRATEGY.md`,
`docs/PAPER_DRAFT_MAPPING.md` and `docs/RESEARCH_STATUS_OVERVIEW.md` give scope, assignment and
history. They also describe results, often in older wording. Never review a sentence against them.

## Editing this guide

A bundle section holds what to examine, the kinds of mistake that recur there, and where to
look. It holds no number, formula, sign, expected sentence, verdict or severity. When a review
teaches something, add the question that would have found it, and record the answer in the
theorem, the source, the paper or the issue. `tests/test_reviewer_instructions.py` fails on
digits, mathematical relations and verdict words in the bundle sections, and on a path or Lean
name that does not resolve. Cite a paper by its subject or author there, not by its number. The
test cannot see a fact written in plain words, so read for those.

---

## Where the truth lives

Read in this order. A higher row wins over a lower one.

| Question | Read | Do not rely on |
|---|---|---|
| What is proved, under which hypotheses | the statement of the declaration, with every definition and structure it mentions unfolded | its name, docstring, module header, the `claims` text in `bundle_metadata.json`, a strategy or status document, a roadmap, this guide |
| What a source says | the source at the page or equation, from `Lit-Search/` in the workspace, or the arXiv copy if that is absent. Name the version, since equation numbers move | an abstract, a registry entry, another paper's account of it |
| What a number is | the canonical function in `src/core/formulas.py`, run with the inputs the sentence names, and compared with the theorem behind it | a value in a figure, a review, a draft or an issue |
| What was recently corrected, or is being corrected | the correction issues and pull requests that name the bundle, with their comments | silence: an issue you could not open is not an issue that does not exist |
| What is settled as false | `KERNEL_NOGO_REGISTRY` in `src/core/constants.py`, and the theorem each entry names | the prose summary alone |
| What was searched for prior art | the newest search, whether in `prior_art_novelty.md` or `first_claims.md` in the bundle directory or on a correction issue, then your own search | the draft, or a search file that a later search has overtaken |

Print live statements for the declarations a bundle leans on. Start from `apex_theorems` in its
`bundle_metadata.json` and every Lean name in its draft, then read the neighbours in the same
modules, because a correction often arrives as a new declaration beside an old one, or in a new
module. The pattern is matched against the module and the full name. A broad one prints a great deal:

```bash
uv run --no-sync python - 'REGEX' <<'PY'
import re, sys
from pathlib import Path
from scripts.lean_dep_store import read
hits = [d for d in read(Path("lean/lean_deps.json"))
        if not d["autogen"] and re.search(sys.argv[1], f'{d["module"]} {d["name"]}')]
for d in hits:
    print(d["kind"], d["name"], "\n  ", d["type"], "\n   fields:", d["structure_fields"],
          "\n   project axioms:", d["axiom_deps_project"])
sys.exit(0 if hits else "No declaration or module matches. Check the pattern.")
PY
```

The printed type names definitions without unfolding them. Open the `.lean` source for each
definition, structure and class it mentions.

Find corrections, open and closed. Start with the bundle's "make the bundle ready to submit" issue
and its comments. Then search each bundle that shares the claim, and the subject as well, since an
issue does not always name the bundle. An error from this command is not an empty result:

```bash
for kind in issue pull-request; do
  gh api -X GET search/issues -f q="repo:NetRxn/SK_EFT_Hawking is:$kind \"<BUNDLE or subject>\"" \
    -f per_page=100 --jq '.items[] | "\(.number) \(.state) \(.title)"'
done
gh api repos/NetRxn/SK_EFT_Hawking/issues/<N>
gh api --paginate repos/NetRxn/SK_EFT_Hawking/issues/<N>/comments
```

**An issue tells you where to look. It is not a verdict.** Check its argument against the
statement or the source yourself.

- If the draft and the proof agree and an open issue disputes the proof, check the argument. If it
  holds, the sentence is wrong even though it matches the proof. If you cannot settle it, report
  the claim as contested. Agreement with a disputed theorem is not a pass.
- If the draft is right but the proof it needs is in an open pull request, read the statement there
  and report what must land first. If the proof is here and only other text is pending, the
  sentence passes.
- If you cannot reach GitHub, say that corrections were not checked.

A finding that a claim is missing, underived or wrong follows
`docs/WAVE_EXECUTION_PIPELINE.md` § Evidence for a finding against a manuscript claim.

---

## Mistakes to look for in every bundle

Apply each question to every load-bearing sentence, in the abstract, body, captions and
conclusion. Look for the error in both directions: a sentence that claims too much, and a
sentence that withholds or hedges what is now proved. Do not flag wording for differing from
an earlier draft.

1. **Which object.** Several quantities often share a name: two noise sources, two operators, two
   lengths, a lattice value and a continuum value, a model and a device. State which one the
   sentence means and which one the theorem is about. A true theorem about the other object
   does not back the sentence.
2. **Assumed or derived.** Find where the conclusion enters. If it is a hypothesis, a structure
   field, a definition or an adopted range, the sentence may not present it as derived,
   predicted or explained. A theorem that returns its own hypothesis derives nothing.
3. **Hypotheses, both ways.** List the hypotheses in the signature, including those inside
   structures and definitions, and the physical content assumed before the formal statement
   begins, such as what is held fixed or set to one. The sentence must state each one that matters. The reverse is also an error: calling
   a theorem conditional when its signature no longer carries the condition.
4. **Is the hypothesis or structure empty.** Ask whether anything satisfies it, and whether
   everything does. Either makes the theorem say less than the sentence.
5. **Reach.** Compare the parameter points, sizes, dimensions, models and regimes in the statement
   with those the sentence implies. A result at named points is not a result on the range between
   them.
6. **Not determined, or refuted.** Failure to derive a claim does not show that it is false, and
   a claim left open by the theorem may be neither asserted nor denied. Check which of the two
   the theorem supports.
7. **Existence, bound or value.** Distinguish an unspecified constant from a stated one, an
   infimum from an attained minimum, a bound from an estimate, a bracket from an exact value, and
   a bound on a planned quantity from a bound on what the construction actually outputs.
8. **Conventions in a number.** Recompute it, naming what is counted, the regulator, the
   normalisation, the sign and the one- or two-sided convention. Each occurrence must carry
   enough of these to reproduce it. Two different numbers may both be right under different
   counts; two equal ones may hide a mismatch.
9. **Dropped factors and flattering comparisons.** For an estimate, find every coefficient in the
   source formula, and whether the source computes it. Then compute the ratio to the observation
   and see whether the words used for the agreement fit it.
10. **Cause.** When the text says why something happens or fails, find the statement that shows
    that cause. A true failure with the wrong reason is a wrong sentence. A theorem that joins two
    facts does not show that one causes the other.
11. **Cited or proved.** Split each chain into the steps Lean proves and the steps the literature
    supplies. The text must not let a proved step lend its standing to a cited one.
12. **Priority.** For every sentence that says or implies "first", "only" or "no prover has",
    read the newest recorded search and its date, then search again, code repositories included. A library that has a
    more general theorem counts. Failure to find is reported as the outcome of a dated search. A
    result taken from another project is credited where it is used.
    **Mandatory pre-submission checks.** Read the current bundle's prior-art record and
    subsequent correction records. Independently of whether the draft makes a priority
    claim, verify every still-open check explicitly required before submission. Do not
    treat a check as resolved without evidence of its completion; if it remains open
    or cannot be verified, report the unmet submission requirement. An unavailable
    source is not evidence of absence.
13. **Weight.** Ask whether an elementary fact is presented as a main result, and whether the
    main result is the strongest one the substrate now holds.
14. **Names.** Resolve every declaration, module and count. Check that each expansion of an
    acronym and each attribution matches the source.
15. **Shared claims.** Where two bundles state the same thing, compare the object, the
    conventions and the hypotheses as well as the number. When they differ, establish which one
    the proof supports. Matching wording is not a virtue if both are out of date.

## Review depth

| Tier | Depth |
|---|---|
| Flagship | Review-paper style. Check each cited claim against the current statement in the bundle it comes from |
| Deep | Consistency inside the bundle, then across its bridges |
| Letter | Stands alone. Do not penalise absent breadth |
| Infrastructure | Software or methodology. Each worked case traces to a reproducible run or a pinned counterexample |
| Experimental | Light review, with an audit of device parameters against the team's published values |

Tiers are assigned in `scripts/bundle_registry.py`. In every bundle, check project axioms and
`sorry` through `scripts/validate.py`, and take counts from `docs/counts.json`.

---

# Bundles

Each section adds to the questions above and does not replace them. Module lists are entry
points, not limits.

### F. Fluid-Based Approaches to Fundamental Physics — A Formally Verified Survey

**Where to look:** the current draft and correction issues of every bundle F cites;
`docs/ARCHITECTURE_SCOPE.md` for the text F takes from it.

**Examine:**
- Whether each claim taken from another bundle matches what that bundle's proof supports today.
  F inherits errors, and keeps them after the source bundle is corrected.
- Whether F states a hypothesis that the source bundle states, or drops it for brevity.
- Whether each mechanism F calls a prediction of the substrate is derived in it.
- Whether each no-go for a physical scenario rests on the reason given.
- Whether F relies on a bundle that is still in preparation, and says so.

### D1. Analog Hawking across three platforms

**Where to look:** `lean/SKEFTHawking/WKBConnection.lean`, `lean/SKEFTHawking/SecondOrderSK.lean`,
`lean/SKEFTHawking/AcousticMetric.lean`, `lean/SKEFTHawking/PolaritonTier1.lean`,
`lean/SKEFTHawking/GrapheneNoiseFormula.lean`, `lean/SKEFTHawking/DiracFluidWKB.lean`;
`EXPERIMENTS` in `src/core/constants.py`.

**Examine:**
- The dissipative correction at the parameters the text names, recomputed, with its order in the
  expansion stated.
- Whether the connection formula in the text is the one in the theorem, and which corrections it
  includes. "Exact" needs a theorem without an expansion.
- Whether every platform uses the same dimensional convention for density.
- The feasibility estimate: its inputs, and whether they are measured or assumed.
- Any claim about how much of the formalisation is reused across platforms, recounted, with the
  counting rule stated.

**Bridges:** E1 for polariton device values, E2 for graphene device values, D12 for the noise
spectral convention.

### D2. Anomaly constraints on SM particle content

**Where to look:** `lean/SKEFTHawking/GenerationConstraint.lean`,
`lean/SKEFTHawking/WangBridge.lean`, `lean/SKEFTHawking/ModularInvarianceConstraint.lean`,
`lean/SKEFTHawking/Z16AnomalyComputation.lean`, `lean/SKEFTHawking/RokhlinBridge.lean`,
`lean/SKEFTHawking/AlgebraicRokhlin.lean`, `lean/SKEFTHawking/RokhlinHMRankFour.lean`,
`lean/SKEFTHawking/EvenUnimodularRanks.lean`, `lean/SKEFTHawking/SPTClassification.lean`,
`lean/SKEFTHawking/TPFEvasion.lean`; `docs/SIXTEEN_CONVERGENCE_STATUS.md` and
`docs/PERMANENT_TRACKED_HYPOTHESES.md`, both checked against the statements.

**Examine:**
- For each condition on the generation count: which fermion content it assumes, and whether the
  sentence names it. Rework the condition for the other content.
- Whether each condition is imposed on a fermionic theory or on a bosonised one, and whether the
  text compares two conditions on the same footing. Recompute any combined minimum.
- For signature divisibility: for each factor, whether it is proved, cited or assumed, and for
  which class of forms or manifolds.
- Whether the bordism and Ext steps are computed, cited or posited. Unfold the carrier types, and
  confirm that the Ext computation belongs to the group the text uses it for.
- Whether the gapped-interface hypothesis has physical content as stated. Try to prove it.
- The names behind each evasion mechanism, against the source papers.
- Whether a theorem derives anything from the spinor structure, or it only motivates.

**Bridges:** L2 for the generation condition, D4 for the Drinfeld centre.

### D3. Emergent gravity through BH thermodynamics

**Where to look:** `lean/SKEFTHawking/InducedNewtonConstant.lean`,
`lean/SKEFTHawking/HeatKernelExpansion.lean`, `lean/SKEFTHawking/LinearizedEFE.lean`,
`lean/SKEFTHawking/NonlinearEFE.lean`, `lean/SKEFTHawking/HigherCurvatureStructure.lean`,
`lean/SKEFTHawking/ADWMechanism.lean`, `lean/SKEFTHawking/TetradGapEquation.lean`,
`lean/SKEFTHawking/EinsteinCartanExtension.lean`, `lean/SKEFTHawking/GravitationalWaves.lean`,
`lean/SKEFTHawking/BHThermodynamicsFourLaws.lean`,
`lean/SKEFTHawking/EvaporationTurnoverNoGo.lean`,
`lean/SKEFTHawking/BHEntropyMicroscopic.lean`, `lean/SKEFTHawking/HorizonWittBoundary.lean`.

**Examine:**
- Every form of the induced Newton constant: what kind of field is counted, how many components
  it has, and which cutoff is used. Recompute the coefficient from those. Do the same for each
  number derived from it.
- The gap equation: which action and channel it comes from, whether a critical coupling is derived
  or assumed, how species are counted in it, and what each bifurcation statement covers.
- The torsion scale: the field count behind it, and the experimental bound at its source.
- The black-hole regimes: where the sign on each side of the critical mass comes from, and what
  the evaporation law determines at the order used.
- The entropy terms: which logarithm comes from which calculation, and what is assumed about the
  boundary theory.
- The post-Newtonian ratios and the higher-curvature basis, re-derived in the stated convention.
- Any use of the gravitational-wave speed, with the L1 questions.

**Bridges:** L1, L3, D4 for the horizon category, D5 for the heat-kernel vacuum coefficient.

### D4. Topological quantum computation foundations

**Where to look:** `lean/SKEFTHawking/IsingBraiding.lean`, `lean/SKEFTHawking/Uqsl2.lean`,
`lean/SKEFTHawking/S3CenterAnyons.lean`, `lean/SKEFTHawking/WRTInvariant.lean`,
`lean/SKEFTHawking/FermiHubbardDimer.lean`, `lean/SKEFTHawking/QECHolographyBridge.lean`,
`lean/SKEFTHawking/RTCasiniHuertaBounds.lean`,
`lean/SKEFTHawking/FKLW/SolovayKitaevLengthBound.lean`,
`lean/SKEFTHawking/FKLW/FibonacciBraidWordLength.lean`.

**Examine:**
- The compile-length question under D8, for the Fibonacci theorems.
- Knot invariants and modular data, recomputed with the framing and normalisation stated.
- Which parts of the holographic and entropy-bound sections rest on a tracked hypothesis, read
  from the signatures.
- Priority claims for quantum groups and fusion categories.

**Bridges:** D2 for the Drinfeld centre, D3 for the horizon category, D6 and D8 for compilation.
A shared result has one home and is cited from the others.

### D5. Dark sector under substrate constraints

**Where to look:** `lean/SKEFTHawking/StrongCPTopologicalDE.lean`,
`lean/SKEFTHawking/DeSitterVacuumScale.lean`,
`lean/SKEFTHawking/JacobsonThermoGRDarkEnergy.lean`,
`lean/SKEFTHawking/DarkSectorClassificationExtension.lean`, `lean/SKEFTHawking/BBN.lean`,
`lean/SKEFTHawking/SFDMMergerForecast.lean`, `lean/SKEFTHawking/EquivalencePrinciple.lean`; the source paper of each dark-energy mechanism.

**Examine:**
- For each dark-energy estimate: the complete source formula, every coefficient in it, and which
  of them the source calculates. Compute the ratio to the observed density with the value and
  data release named.
- For each magnitude a mechanism is said to reproduce, what was put in and what came out.
  Convert any temperature or energy scale to common units before accepting a comparison.
- Whether two mechanisms are shown to exclude each other, or only not to add.
- For each dark-matter mechanism: whether its classification follows from a computation or is
  assigned, and which inputs the merger forecast uses.
- The anomaly count of each hidden sector, redone.
- The nucleosynthesis bounds at their source, and which mechanisms the partition assigns where.

**Bridges:** D3 for the vacuum coefficient, D2 for the anomaly classification.

### D6. Formally Verified Fault-Tolerant Quantum Computation Substrate

**Where to look:** `lean/SKEFTHawking/FaultTolerance/AGP/Threshold.lean`,
`lean/SKEFTHawking/FaultTolerance/ConcatenatedComposition.lean`,
`lean/SKEFTHawking/FaultTolerance/MalignantUnionBound.lean`,
`lean/SKEFTHawking/FaultTolerance/GaugingQEC.lean`,
`lean/SKEFTHawking/FaultTolerance/ShorTGateCount.lean`; the threshold and gauging papers.

**Examine:**
- Which recursion the threshold uses, compared term by term with the published one, and which
  noise model and rectangle construction its hypotheses describe.
- Whether an overhead is proved for a code or defined as a function and then bounded.
- Whether a lower-bound or separation claim covers all schemes or one comparison function.
- Resource counts: which circuit is counted, and the compile-length question under D8.

**Bridges:** D8 for compilation, D4 for foundations, I1 for falsifier methodology.

### D7. Classical Simulability and Quantum Advantage via Tensor Networks: A Formally Verified Demarcation

**Where to look:** `lean/SKEFTHawking/BeliefPropagation.lean`,
`lean/SKEFTHawking/BPLDPSimulability.lean`, `lean/SKEFTHawking/AnalogHawkingDemarcation.lean`,
`lean/SKEFTHawking/ChernBridge.lean`, `lean/SKEFTHawking/KibbleZurekUnruh.lean`; the two
tensor-network source papers.

**Examine:**
- Whether the headline equivalence says something in each direction, or unfolds a definition.
- Whether the generality claimed is visible in the theorem's type parameters, or the statement
  fixes a particular case.
- What "converges" means in each theorem: which graphs, which potentials, how many sweeps, and
  whether the limit is the exact marginal.
- Whether the loop screen detects failure of convergence or only the presence of certain loops.
- Whether simulability is a statement about an algorithm's cost or a name given to a condition.
- Whether the Chern quantity here is the one the text says it is (see the bridge).

**Bridges:** D11 for the Chern objects, I3 for the large-deviation substrate.

### D8. Kernel-Verified Universal Quantum Gate Compilation — Alphabet-Agnostic Solovay-Kitaev across Dimensions

**Where to look:** `lean/SKEFTHawking/FKLW/CliffordTCompiler.lean`,
`lean/SKEFTHawking/FKLW/CliffordTQuantitative.lean`,
`lean/SKEFTHawking/FKLW/ConcreteWordLengthBound.lean`,
`lean/SKEFTHawking/FKLW/FibonacciBraidWordLength.lean`,
`lean/SKEFTHawking/FKLW/GenericSUdQuantitative.lean`,
`lean/SKEFTHawking/FKLW/CliffordCCZSU8LiteralHeadline.lean`,
`lean/SKEFTHawking/FKLW/MukhopadhyayToffoliUnconditional.lean`.

**Examine:**
- **The compile-length question.** Find the conjunct that bounds a length, and unfold the function
  it bounds. Decide whether that function takes the compiled word or only the target accuracy.
  Then find the theorem, if any, whose bound is on the word the compiler emits, and see whether
  its constants are stated or only exist. Compare with what the sentence says is bounded.
- The length exponent: which recursion gives it, and whether that recursion is the one proved.
- The accuracy range in which each theorem speaks, in the dimension named.
- For each higher-dimensional alphabet: which generators the density proof uses, and whether a
  gate the text calls essential is needed by the route cited.
- Whether a lower bound is conditional, read from its current signature, and whether minimality is
  claimed beyond it.
- Scope: implementation, tuning, certificate formats and other projects stay out of the draft.

**Bridges:** D4 for the Fibonacci anchor, D6 for fault tolerance, D9 for the channel-distance conversion.

### D9. Kernel-Verified Quantum-Network and Device-Characterization Certification Substrate

**Where to look:** `lean/SKEFTHawking/QuantumNetwork/`, in particular `DiamondSDPDuality`,
`DiamondNormAttainment`, `GeneralizedAmpDamp`, `SharpFannesAudenaert`, `Envelope`,
`QuantumFDTFloor`, `AmplifierNoiseLimit`, `SecretKeyRate`, `NetworkCapacityStrongDuality` and
`CoherenceFidelity`.

**Examine:**
- For each channel distance: exact or bracketed, for which channels, and in which normalisation of
  the diamond norm. Convert the literature value before comparing.
- For each device statement: which part is a theorem about a model, and which part identifies the
  device with the model. The text must keep them apart.
- For the amplifier noise bound: which theorem the text relies on, whether that theorem derives the
  bound or takes it as a hypothesis, for which amplifiers, states and gains it holds, and whether
  its units are consistent. Before judging either way, run the lookup in "Where the truth lives" on
  the subject, not only on the theorem the draft names.
- The regime hypothesis of each entropy inequality.
- Which results come from PhysLib, and whether they are described as used or as re-derived.
- For each asymptotic, optimality or converse statement, whether it is proved, cited or open.
- Whether a numerical threshold is proved or quoted.

**Bridges:** D8 for compiled gates, D6 for the logical layer, I3 for large deviations, D12 for the readout envelopes.

### D10. Kernel-Verified Foundations of Computational Quantum Chemistry & Open-System Dynamics

**Where to look:** `lean/SKEFTHawking/MolecularHamiltonian.lean`,
`lean/SKEFTHawking/MolecularHamiltonianCore.lean`,
`lean/SKEFTHawking/MolecularSobolevDomain.lean`,
`lean/SKEFTHawking/MolecularElectronSpace.lean`, `lean/SKEFTHawking/MolecularGroundState.lean`,
`lean/SKEFTHawking/MolecularExplicitBound.lean`,
`lean/SKEFTHawking/HohenbergKohnUniqueness.lean`,
`lean/SKEFTHawking/LevyLiebFunctional.lean`, `lean/SKEFTHawking/LindbladGenerator.lean`,
`lean/SKEFTHawking/LindbladSemigroup.lean`, `lean/SKEFTHawking/LindbladCPSemigroup.lean`,
`lean/SKEFTHawking/NEGFTransportCertificate.lean`; `papers/D10/prior_art_novelty.md` and
`ATTRIBUTION.md`.

**Examine:**
- Each self-adjointness sentence: which operator, on which domain and Hilbert space, and whether
  the theorem is about the operator itself or about its closure.
- Which theorems carry analytic or channel hypotheses today. Read the signatures, not an earlier
  list of disclosed inputs.
- The energy bound: which interactions and symmetries it uses or discards, the units, and whether
  the energy is shown to be attained.
- Each statement about a domain: equality of subspaces, or equivalence of norms as well.
- The density-functional layer: whether any instance of its structures exists, and what that does
  to a statement about a molecule.
- Positivity: whether it is shown for the dissipator, the generator or the semigroup.
- Results shared with or taken from other Lean libraries, against the attribution file and the
  libraries themselves.

**Bridges:** D9 for channels and trace distance.

### D11. Kernel-Verified Topological Band Theory & Metamaterial Substrate

**Where to look:** `lean/SKEFTHawking/TopologicalBand/`, in particular `FHSLatticeGauge`,
`HaldaneContinuumChern` and `HaldaneChernComparison`; `lean/SKEFTHawking/GrapheneBand/`, in
particular `HaldaneWitness`;
`lean/SKEFTHawking/PhononicBandGap.lean`, `lean/SKEFTHawking/ExceptionalPoint.lean`,
`lean/SKEFTHawking/EffectiveMediumBounds.lean`; `papers/D11/prior_art_novelty.md`.

**Examine:**
- For each Chern number: lattice sum, Berry-curvature integral or bundle invariant. Where the text
  equates two of them, find the theorem that does so, and list its models, parameters and meshes.
- The sign, from the definition, with the parameters and grid that belong to it.
- What a failed or coarse-grid value shows. If the text gives a reason, check it on the sampled
  data against the admissibility condition in the source paper. The Lean frames and that paper may
  use "admissible" for different conditions, so say which one the sentence means.
- Whether a restriction on grids comes from the invariant or from one formula for the frame.
- Whether a classification or phase boundary is claimed from isolated grid values.
- What the refutation theorems establish, and whether part of it is elementary linear algebra.
- Each structural condition on frames and charts, disclosed where it is used.
- Any bulk-boundary statement: find the theorem.

**Bridges:** D7, whose Chern quantity must be compared by definition; D1 and E2, for the line
between band structure and hydrodynamics.

### D12. Kernel-Verified Detector & Readout Metrology — From Photon Statistics to Composite Fidelity Ceilings

**Where to look:** `lean/SKEFTHawking/Detection/`, `lean/SKEFTHawking/Electrothermal/`,
`lean/SKEFTHawking/Control/`; the bolometer sources the draft cites;
`papers/D12/prior_art_novelty.md`.

**Examine:**
- **The noise source.** For each Johnson-noise factor, identify the resistor that makes the noise:
  the detector itself or something in series. Derive the current response of that source from the
  coupled circuit and heat equations, with the bias stated, then compare the theorem, its name and
  the sentence. Carry the result through every floor and worked ratio that uses it.
- Sign and magnitude of feedback: which statements need stability, and what is lost when only a
  magnitude is used.
- Spectral conventions: one- or two-sided, and incident or absorbed power.
- Definitions that contain physics, such as a noise theorem or flatness of a spectrum built into a
  predicate, and whether the text says so.
- Whether an identity between spectral densities is a derivation or a resemblance.
- Each worked example: whether it has signal, and whether the ceiling it illustrates binds.
- Any rule of thumb the text argues against: who holds it, whether a source shows that, and under
  which conditions it fails.
- Which composite ceilings consume which floors, read from the dependency data.

**Bridges:** D9 for readout envelopes and binary measurement, D1 for the noise spectral convention.

### L1. GW170817 / vestigial-graviton

**Where to look:** `lean/SKEFTHawking/GravitationalWaves.lean`,
`lean/SKEFTHawking/InducedTensorSpeed.lean`, `lean/SKEFTHawking/InducedPhotonSpeed.lean`,
`lean/SKEFTHawking/VestigialSusceptibility.lean`;
`docs/references/L1_TENSOR_PHOTON_PROPAGATION_CONTRACT_2026-11-07.md`; the observational paper.

**Examine:**
- Where the relation between propagation speed and the substrate parameter comes from. Unfold the
  definition, and look for a derivation from the dynamics.
- Where the parameter's range comes from. A factor built on an adopted range inherits that status,
  however large it is.
- Whether the mode constrained is the mode that was observed.
- The observational bound at its source, with its sign convention and assumptions, and the window
  recomputed from it.
- Whether a cancellation is exact, leading order or dependent on the regulator.
- Which constructions the conclusion covers, including this project's own.

**Bridges:** D3 and F for the same speed.

### L2. Three generations from modular invariance

**Where to look:** `lean/SKEFTHawking/WangBridge.lean`,
`lean/SKEFTHawking/GenerationConstraint.lean`,
`lean/SKEFTHawking/EvenUnimodularRanks.lean`, `lean/SKEFTHawking/A1Ext.lean`,
`lean/SKEFTHawking/A1ExtSubstantive.lean`; the proposal the framing condition is taken from.

**Examine:**
- The D2 questions on fermion content, on bosonisation and on signature divisibility.
- Which step is an adopted physical condition, and whether the abstract and title present the
  conclusion as conditional on it.
- Whether the central-charge arithmetic follows from the content the text names.
- Whether the Ext computation enters the argument, or stands beside it.

**Bridges:** D2.

### L3. BCH four laws by regime

**Where to look:** `lean/SKEFTHawking/BHThermodynamicsFourLaws.lean`,
`lean/SKEFTHawking/EvaporationTurnoverNoGo.lean`,
`lean/SKEFTHawking/EvaporationCutoffTerm.lean`; the acoustic black-hole source and the
Schwarzschild source. Take readiness from `docs/BUNDLE_READINESS_HEATMAP.md`.

**Examine:**
- Where the sign of the temperature change enters on each side of the critical mass: in the
  classifier, in a hypothesis or in a derivation.
- What the evaporation law fixes on each side at the order used, and what the next order adds.
  Apply the question on "not determined, or refuted" to every sentence about cooling, remnants or
  extremality.
- The acoustic source: which fluid and geometry it treats, and which direction of temperature
  change it finds. Keep it apart from other analog systems.
- Whether a profile in the text is derived or chosen.

**Bridges:** D3 and F for the same regimes.

### I1. Verification methodology with worked cases

**Where to look:** `lean/SKEFTHawking/SKDoubling.lean`,
`lean/SKEFTHawking/TetradGapEquation.lean`,
`lean/SKEFTHawking/EWBaryogenesisChiralityWall.lean`, `lean/SKEFTHawking/GaugingStep.lean`;
`docs/WAVE_EXECUTION_PIPELINE.md`; `docs/review_finding_supersessions.json`.

**Examine:**
- For each worked case: what was claimed first, what the counterexample or proof showed, and the
  run or commit that shows it.
- The physics of each worked case, not only the method. For the baryogenesis case, check each
  condition the scenario needs against its source, and find which symmetry the anomaly concerns. Read whether
  the theorem derives the conclusion or takes it into a definition.
- Whether the pipeline described is the one in use.

### I2. Verified statistical estimators + lean-tensor-categories

**Where to look:** `lean/SKEFTHawking/VerifiedJackknife.lean`,
`lean/SKEFTHawking/SU2kSMatrix.lean`, `lean/SKEFTHawking/FibonacciBraiding.lean`,
`lean/SKEFTHawking/FibonacciMTC.lean`.

**Examine:**
- Whether each software claim traces to a passing test, and each formal claim to a statement.
- Whether modular data is proved at every level or at listed levels.
- The state of any upstream contribution, from the upstream repository.

### I3. Verified Stochastic Calculus for Mathlib4 — Stochastic Integral, Quadratic Variation, Itô's Lemma, and Large-Deviation Foundations

**Where to look:** `lean/SKEFTHawking/Itô/`, `lean/SKEFTHawking/LDP/`; the Mathlib source at the
pin in `lean/lakefile.toml`.

**Examine:**
- For each named theorem of stochastic calculus: which integrands, processes and time sets it
  covers, compared with the textbook theorem of that name.
- Whether the rate-function predicate and the compatibility class are satisfied by the examples
  the text has in mind.
- Which results are Mathlib's, with authors checked at the source.
- Claimed uses in other bundles, traced to a declaration that uses the class.
- Claims of coordination with maintainers, traced to a public record.

**Bridges:** D7 and D9.

### E1. Paris-LKB polariton letter

**Where to look:** `lean/SKEFTHawking/PolaritonTier1.lean`; the team's published device values;
`PARAMETER_PROVENANCE` in `src/core/provenance.py`.

**Examine:**
- Each device value at its table, figure or equation, with units and the sample it belongs to.
- The feasibility estimate, recomputed from those values, with assumed inputs named.

**Bridges:** D1.

### E2. Dean-Kim-Lucas graphene letter

**Where to look:** `lean/SKEFTHawking/DiracFluidMetric.lean`,
`lean/SKEFTHawking/DiracFluidWKB.lean`, `lean/SKEFTHawking/GrapheneHawking.lean`,
`lean/SKEFTHawking/GrapheneNoiseFormula.lean`; the team's published device values.

**Examine:**
- Each device value, as for E1.
- Which transport regime the prediction needs, and whether the device is in it.

**Bridges:** D1, and D11 for the line between hydrodynamics and band structure.
