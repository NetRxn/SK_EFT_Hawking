# Phase 6AA–6AQ: Implications of the Quantum-Information Substrate Arc

## Technical and Real-World Implications

**Status:** the planned phases are complete, and several results have been extended since July.
**First written:** 2026-07-11. **Checked against the library and the D8 and D9 drafts:** 2026-12-28
**Classification:** Research overview, for technical and non-technical readers
**Paper drafts:** [D9](../../papers/D9/paper_draft.tex) for channels, devices and networks, and [D8](../../papers/D8/paper_draft.tex) for compilation. They hold the full statements, sources and comparison with other formal work. Neither has been submitted.
**Builds on:** [the verified-compilation arc, Phases 6x–6z](Phase6x-6z_VerifiedQuantumCompilation_Implications.md)

---

## Executive Summary

The earlier compilation arc proved that any quantum gate can be approximated by a sequence of basic gates, with bounds on error and length. These phases add checked mathematics for three separate questions: how far apart two quantum operations are, what limits the readout of a device, and what a quantum network can deliver.

For devices and networks, D9 describes the result as a chain. It starts from stated device or link parameters and ends in a proved interval for an error or a fidelity. Two findings about such chains matter as much as the chain itself:

- **An average is a weak guide to a worst case.** Randomized benchmarking measures an average fidelity. The library proves that this number can refute a claimed worst-case error budget. It proves no bound in the other direction. Published bounds exist, but they grow with the square root of the average infidelity, so they are much looser.
- **A proof can show which assumption is wrong.** Published readout data for a superconducting qubit violate a proved floor at one of two operating points. The mathematics is checked, so the fault lies in the one physical assumption that links it to the experiment, and the chain shows exactly where that is.

---

## What This Arc Adds

### Telling two operations apart

The diamond distance is the best any experiment can do at distinguishing two quantum operations in a single use.

- `rectDiamondDist_eq_choiSDP`: the distance between any two finite-dimensional channels equals the value of an optimization problem (a semidefinite program) that computers can solve. The best input and the best certificate both exist. The July version, `diamondDist_eq_choiSDP`, covered only channels with equal input and output dimension.
- `diamondDist_unitaryKraus_le`: if two unitary gates are within ε as matrices, they are within ε as physical operations. Here "as matrices" means in operator norm.
- `diamondDist_unitary_smul_phase`: gates that differ by an overall phase are the same operation, so the previous bound is not always tight.
- `diamondDist_errorBasisKraus_pair` and `diamondDist_unitaryKraus_eq`: exact distances for two mixtures over the same unitary error basis, which includes Pauli noise on any number of qubits, and for any two unitary gates.

### Entropy

- `quantum_fannes_audenaert_sharp`: how much entropy can change between two nearby states, with the best possible constant, for trace distance up to 1 − 1/*d*. The remaining range is not covered.
- `repo_subadditivity` and `mirsky_unconditional`: subadditivity of entropy, and a bound on how far eigenvalues move under a perturbation.

Subadditivity and the deeper entropy inequalities are taken from the PhysLib library, not proved again.

### Average fidelity

- `avgGateFidelity_eq`: the average fidelity of a gate in any dimension follows from its entanglement fidelity by a simple formula.
- `avgGateFidelity_diamondDist_bound`: a measured average fidelity gives a **lower** bound on the worst-case error. No upper bound proportional to the average infidelity can hold. The draft gives the argument, which is not itself formalized.

### Networks and key rates

- `endToEndFidelity`: a formula for the fidelity after a chain of entanglement swaps, for the standard Werner-state model. `swapChain_fidelity_envelope` proves that it stays between 1/4 and 1 when the links do.
- `teleportAvgFidelity_horodecki_unconditional`: the average fidelity of teleportation, with every integral proved.
- `dejmps_single_step_can_decrease`: a counterexample. One step of a standard purification protocol can lower the fidelity of a state that starts above one half.
- `bb84_crossover_exists`: the BB84 key-rate formula reaches zero at an error rate strictly between 0 and one half. This concerns the asymptotic formula, not the security of the protocol.
- `maxFlow_eq_minCut`: the largest flow through a network equals its smallest cut.

The repeaterless rate limits `plobBound` and `erasureBound` are **formulas** here. Their properties are proved. That they are the true limits for the physical channels is cited from the literature.

### Compiling gates

- `kmm_completeness`: every 2×2 unitary matrix with entries in the right number ring, and determinant a power of ω = e^{iπ/4}, is exactly a product of Clifford and T gates.
- `cliffordTCompile_correct`: a compilation function that meets its error bound, with a bound on the length of its output, for any one-qubit gate of determinant one and any error below a fixed small threshold.
- `diamondDist_cliffordTCompile_le`: a gate compiled to accuracy ε is within √2·ε of its target as a physical operation.

`cliffordTCompile` is a mathematical function with proved properties. It is not a program that can be run: Lean marks it `noncomputable`. A runnable compiler is the subject of [#620](https://github.com/NetRxn/SK_EFT_Hawking/issues/620). A length that grows only logarithmically in 1/ε is proved in two forms, one that assumes a number-theoretic hypothesis and one that uses extra qubits and guarantees the output state, not the operator norm.

### Device limits

- `avgAssignmentError_combined_floor`: a floor on readout error from relaxation during the measurement and from thermal population. It takes two physical assumptions, both stated in the theorem.
- `readoutDecayProb` and `thermalExcitedPop`: the two underlying probabilities. The thermal one is derived from the two-state canonical ensemble.
- `expNeg_enclosure`: brackets exponentials between rational numbers, so a floor can be evaluated in exact arithmetic.
- `added_noise_ge_haus_caves`: the quantum limit on the noise added by a phase-preserving linear amplifier, for pure states. In July this was a cited assumption. It has since been proved.

---

## Result Highlights

| Theme | Result | Status |
|---|---|---|
| Diamond distance | Equals a semidefinite program, both optima attained | Proved for channels of any finite dimensions |
| Diamond distance | Exact values for error-basis mixtures and unitary gates | Proved |
| Benchmarking | Average fidelity bounds worst-case error from below | Proved |
| Entropy | Sharp continuity bound | Proved for trace distance up to 1 − 1/*d* |
| Networks | Swap chains, teleportation, flow equals cut | Proved for the stated models |
| Networks | Repeaterless rate limits | Formula properties proved; physical meaning cited |
| Compilation | Exact synthesis; compilation with error and length bounds | Proved; not runnable |
| Devices | Readout and amplifier noise floors | Proved from stated physical assumptions |

The theorems named here use only Lean's three standard axioms.

---

## Real-World Implications

**For device characterization.** The practical message is about which measurements certify what. A readout bit-flip rate is already a worst-case number. A full reconstruction of a channel can be turned into one. An average fidelity gives only a loose guarantee, and the library does not yet prove one.

**For quantum networks.** The chain from fiber loss to a bound on rate is checked up to the last step. That step needs a rational bracket for a logarithm, which the library does not have yet, so the final decimals still come from outside Lean.

**For compiler teams.** How an error in a gate's matrix carries over to the gate as a physical operation is a theorem. What remains is engineering: an implementation that can be run, and shorter words.

**For quantum-information theorists.** The definitions and inequalities can be reused in other Lean projects.

**For formal methods.** Several other libraries cover parts of this ground. Two treat the semidefinite program more generally, and two prove the entropy bound over the full range. The section "Related formalizations and scope" of D9 sets these side by side.

---

## What Comes Next

- A Clifford+T or Solovay–Kitaev compiler that can be run.
- A rational bracket for logarithms, so that rate bounds can be evaluated inside Lean.
- A readout model for detectors that weigh the whole signal, in place of the assumption that the published data contradict.
- The remaining range of the entropy bound.
