# Phase 6BA–6BC: Implications of the Computational-Chemistry & Open-System Foundations Arc

## Technical and Real-World Implications

**Status:** the molecular Hamiltonian, transport and open-system results are proved. In the density-functional layer, the constrained search is proved for real electron states, and the Hohenberg–Kohn statements are still conditional.
**First written:** 2026-07-11. **Checked against the library and the D10 draft:** 2026-12-28
**Classification:** Research overview, for technical and non-technical readers
**Paper draft:** [D10](../../papers/D10/paper_draft.tex), which holds the full statements, sources and comparison with other formal work. It has not been submitted.

---

## Executive Summary

These phases carry the project's method, Lean 4 proofs checked down to the logical kernel, into quantum chemistry and open quantum systems. The physics is standard. There are three proved parts and one that is partly done:

1. **Molecules (6BB).** The Coulomb Hamiltonian of any number of electrons around fixed nuclei is essentially self-adjoint, with and without electron spin and exchange symmetry. That is the condition for its energies and time evolution to be well defined. Its lowest energy obeys an explicit bound.
2. **Transport (6BA).** Green's functions, transmission and conductance for a finite device, with a checked upper bound on the conductance of a given number of channels.
3. **Open systems (6BC).** The Lindblad equation for a system in contact with an environment, with proof that its evolution never makes two states easier to tell apart.
4. **Density-functional theory (6BB), partly done.** For electrons with spin, the bottom of the energy spectrum is proved to be the infimum of a search over their densities, the Levy–Lieb principle. The Hohenberg–Kohn statements are proved from assumed inequalities, and nothing here shows that a real electronic system satisfies them.

The fourth point is worth as much attention as the first three. All four parts pass the same mechanical checks. Only three of them say something about a definite object, and no automatic check in the project reports the difference.

---

## What This Arc Adds

### Phase 6BB: the molecular Hamiltonian

- `molecularHamiltonian_isEssentiallySelfAdjoint`: for any number of electrons and any fixed nuclei, the Coulomb Hamiltonian on smooth, rapidly decaying functions is essentially self-adjoint. It takes no unproved hypothesis.
- `antisymmetricHamiltonian_isEssentiallySelfAdjoint`: the same with spin, on the states that electrons can occupy.
- `molecularHamiltonian_closure_domain_eq_sobolev`: the closed operator is defined exactly on the Sobolev space H².
- `isLeast_groundStateEnergy` and `neg_coulombEnergyBound_le_groundStateEnergy`: the lowest point E₀ of the spectrum, and an explicit bound on it, E₀ ≥ −NZ²/2 Hartree for N electrons and total nuclear charge Z. For helium this gives −4 Hartree (`helium_groundStateEnergy_ge`).

The bound ignores electron repulsion and the exclusion principle, so it is not close to the true energy. The library does not prove that a state with energy E₀ exists.

The first version carried three assumptions about the kinetic and Coulomb terms. All three were proved by the end of June 2026 (`kineticOperator_isSelfAdjoint_closure`, `coulomb_isRelBounded`, `molecularPotentialOperator_isSymmetric`). Essential self-adjointness on the smooth functions, the domain, spin and the energy bound came later. The domain and energy results build on the independent [`lean_dft`](https://github.com/hyllios/lean_dft) library, as [ATTRIBUTION.md](../../ATTRIBUTION.md) records.

### Phase 6BB: the density-functional layer

- `hohenberg_kohn_uniqueness` and `hohenberg_kohn_density_injective`: two potentials whose ground states satisfy strict energy inequalities against each other can't share a density.
- `hohenberg_kohn_variational`: the energy functional is smallest at the ground-state density, and only there.
- `levyLieb_functional` and `levyLieb_eq_HK_on_vrep`: the constrained-search functional and its value at a minimizing state.
- `electronLevyLiebData`: the constrained search built from antisymmetric states of electrons with spin, with no unproved hypothesis.
- `groundStateEnergy_eq_iInf_levyLieb`: for any fixed nuclei, E₀ is the infimum, over the densities of those states, of the functional plus the attraction to the nuclei.

In the Hohenberg–Kohn theorems the decisive inequalities are assumptions, not consequences of the molecular Hamiltonian above. The constrained search covers states in the Sobolev space H². The usual functional searches the larger space H¹, and no comparison of the two is proved here. No minimizing state is shown to exist. `lean_dft` has the constrained search without spin, including H¹ and minimizers.

### Phase 6BA: transport

- `negf_spectral_sum_rule` and `spectralFn_posSemidef`: the density of states is non-negative and has the right total weight.
- `spectralFn_eq_gR_broadening_gA`: the relation between the spectral function and the Green's functions, proved for a uniform, energy-independent broadening. General leads are not covered.
- `transmission_nonneg`: the transmission between two leads is never negative.
- `fermiWindow_integral_eq_one` and `landauerConductance_const_transmission'`: when transmission does not depend on energy, the conductance is that transmission times the conductance quantum, at any positive temperature.
- `channelConductance_le_quantum` and `two_channel_no_three_quanta`: *n* channels carry at most *n* conductance quanta if no channel transmits more than it receives, so a two-channel contact can't carry three. `finiteLead_channelConductance_le_quantum` derives that condition for a finite device with finite leads.

The conductance formula itself is a definition here, not a derived result.

### Phase 6BC: open-system dynamics

- `lindblad_generator_CP`: the part of the Lindblad equation that describes quantum jumps is completely positive.
- `gksl_trace_preserving`: the generator has zero trace, so total probability is conserved.
- `lindblad_semigroup` and `isCompletelyPositive_lindbladPropagatorAction`: evolution for one time and then another equals evolution for the sum, and evolution forward in time is completely positive.
- `traceDist_lindblad_monotone`: for any two states, the trace distance never grows forward in time.
- `dampedTwoLevel_population_solves_rate` and `dampedTwoLevel_decay_envelope`: a worked example, a decaying two-level system, with rational bounds on the decay.

---

## Result Highlights

| Phase | Result | Status |
|---|---|---|
| 6BB | Molecular Hamiltonian essentially self-adjoint, with and without spin and antisymmetry | Proved, no unproved hypothesis |
| 6BB | Domain H² and explicit lower energy bound | Proved |
| 6BB | A ground state exists | Not proved here |
| 6BB | Levy–Lieb constrained search for electrons with spin | Proved over H² states, no unproved hypothesis |
| 6BB | Hohenberg–Kohn statements | Proved from assumed inequalities; no real system shown to satisfy them |
| 6BA | Spectral sum rule, positivity, conductance bound | Proved for finite devices |
| 6BA | Spectral relation for general leads | Open |
| 6BC | Lindblad semigroup, complete positivity, shrinking trace distance | Proved for finite dimensions |

The theorems named here use only Lean's three standard axioms.

---

## Real-World Implications

**For computational chemists.** Non-relativistic electronic-structure methods with fixed nuclei take for granted that this Hamiltonian is a well-defined self-adjoint operator. That is now a checked theorem, with spin and exchange symmetry. Whether a ground state exists is a separate question, not proved here. The energy bound is a proof of principle, not a useful estimate.

**For the density-functional community.** The constrained search now holds for real electron states with spin. The Hohenberg–Kohn statements still lack two things: a state that attains the lowest energy, and the strict inequalities.

**For open-quantum-systems researchers.** The decoherence guarantees hold for any Hamiltonian and any finite set of jump operators in finite dimensions. Which bath a given jump operator describes is still a matter for the physics literature.

**For formal methods.** A theorem can pass every mechanical check and still say nothing about a physical system, because nothing satisfies its hypotheses. The draft proposes reporting whether each layer is satisfied by a constructed example. Other Lean projects cover overlapping ground, and some go further: `lean_dft` proves that ground states exist under a condition on the nuclear charge, and two others characterize Lindblad generators completely. The section "Related work" of the draft sets these side by side. No claim of priority is made here.

---

## What Comes Next

- Construct the Hohenberg–Kohn structures from real electron states, and extend the constrained search from H² to H¹.
- Prove the spectral relation for general leads.
- Phase 6BD, fermion-to-qubit mappings and Trotter error bounds, has not started. A Rocq development, QBlue ([arXiv:2509.18583](https://arxiv.org/abs/2509.18583)), already covers part of that ground.
