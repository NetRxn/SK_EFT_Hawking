# Phase 6CA–6CE: Implications of the Topological & Metamaterial Band-Theory Arc

## Technical and Real-World Implications

**Status:** 6CB, 6CD and 6CE are complete. 6CA now has a certified comparison between a grid calculation and the continuum Chern number; its bulk–boundary wave is open. 6CC is open.
**First written:** 2026-07-11. **Checked against the library and the D11 draft:** 2026-12-28
**Classification:** Research overview, for technical and non-technical readers
**Paper draft:** [D11](../../papers/D11/paper_draft.tex), which holds the full statements, sources and comparison with other formal work. It has not been submitted.

---

## Executive Summary

These phases apply the project's method, Lean 4 proofs checked down to the logical kernel, to band theory in condensed matter and materials science. The physics is standard. What is added is a set of machine-checked statements that others can build on, and one result about when a common numerical method can be trusted.

That result concerns the topological (Chern) number of an energy band. It is usually computed on a finite grid, and the method always returns a whole number, whether or not the grid is fine enough. For the Haldane model at three parameter values, the library proves the true continuum value and names a grid that gives it. At one of those values it also proves that a coarser grid gives the **wrong** whole number, even though the grid passes the usual admissibility check.

Around this sit smaller checked models: a mass–spring chain with exact band edges, a two-level model with gain and loss, mixing rules for composites, and graphene in one and two layers.

---

## What This Arc Adds

### Phase 6CA: topological band theory and Chern numbers

**On a grid.** The Fukui–Hatsugai–Suzuki construction assigns a whole number to a band sampled on a grid. The library proves its two basic properties with no assumption about the band:

- `sum_plaquetteArg_eq_two_pi_mul_latticeChern`: the plaquette phases add up to 2π times a whole number.
- `latticeChern_gaugeInvariant`: the number does not depend on the arbitrary phases of the sampled states.

**In the continuum.** For the Haldane model with both hoppings equal to 1 and φ = π/2, the library proves the value of the Berry-curvature integral and its equality with the grid value on a named grid:

| Staggered mass *m* | Continuum Chern number | Grid proved to give it | Value on a 4×4 grid |
|---|---|---|---|
| 1 | −1 (`haldanePauliChern_one`) | 6×6 (`haldane_lattice_eq_continuum_one`) | −1 |
| 5 | −1 (`haldanePauliChern_five`) | 18×18 (`haldane_lattice_eq_continuum_five`) | **0** (`haldane_four_grid_ne_continuum_five`) |
| 6 | 0 (`haldanePauliChern_six`) | 10×10 (`haldane_lattice_eq_continuum_six`) | 0 |

At *m* = 5 the curvature is concentrated near one point and the 4×4 grid steps over it.

**What is not proved:** the Chern number for every mass in the topological window, a general rule for how fine a grid must be, or the correspondence between bulk topology and edge states.

### Phase 6CB: acoustic band structure

For a chain of two alternating masses joined by springs:

- `acousticBloch_spectrum` and `acousticBloch_eigenvalue_iff`: the two branches are real, ordered, and exhaust the spectrum.
- `phononic_band_gap_exists`: for masses 1 and 2 with unit spring constant and spacing, there is a gap between the branches.
- `band_gap_falsifier`: for the same chain, no state has squared frequency strictly between 1 and 2. Both edges are reached (`branchMinus_at_pi`, `branchPlus_at_pi`).
- `band_gap_rational_enclosure`: a rational interval of frequencies, from 1 to 1.41, that lies inside the gap.

The gap statements are for this one crystal, not for every pair of masses.

### Phase 6CD: non-Hermitian physics and exceptional points

For the standard two-level model with balanced gain and loss *g*:

- `pt_symmetric_real_spectrum_iff`: a real eigenvalue exists exactly when *g*² ≤ 1.
- `exceptional_point_defective`: at *g* = 1 the two eigenvectors merge into one, so the matrix can't be diagonalized.
- `ep_proximity_enclosure`: the function 2√(1−*g*²), which is the separation of the eigenvalues, is at most 1/5 for 99/100 ≤ *g*² ≤ 1.

The model is a single 2×2 matrix with no momentum. Non-Hermitian winding numbers and the skin effect are not formalized.

### Phase 6CE: effective media

- `maxwellGarnett_clausius_mossotti`: the Maxwell–Garnett formula solves the Clausius–Mossotti relation.
- `effectiveMedium_constituent_bounds`: its value lies between those of the two materials, when the inclusion's permittivity is at least the host's. This is weaker than the Wiener and Hashin–Shtrikman bounds, and neither of those is formalized here.
- `effectiveModuli_enclosure` and `voigt_sub_reuss_eq`: for elastic moduli, the ordering of the Voigt and Reuss averages when the first modulus is the smaller, and the exact difference between them. These are statements about the two averages, not about the modulus of a real composite.

The treatment is algebraic. Periodic homogenization, the analytic route, was not attempted.

### Beyond the July plan: graphene

The same library now covers single-layer graphene, including its Dirac points and the slope of the bands there, and Bernal-stacked bilayers. The bilayer gives a useful warning. Changing one block of the Hamiltonian leaves every energy unchanged but describes a different system (`bernal_spectrum_not_determine_model`). No check on energies can tell the two apart. At zero bias, a relation between the components of an eigenvector does (`bernal_chirality_two`, `bernalSwapped_chirality_zero`).

### Phase 6CC: symmetry-protected phases via cobordism

Not started. It was planned as a reading of the project's work on sixteen-fold classifications in the language of topological superconductors.

---

## Result Highlights

| Phase | Result | Status |
|---|---|---|
| 6CA | Whole-number and phase-independence theorems on a grid | Proved |
| 6CA | Grid value equals the continuum value for the Haldane model | Proved at three masses |
| 6CA | A coarser grid gives the wrong value | Proved at one mass |
| 6CA | Bulk–boundary correspondence | Open |
| 6CB | Spectrum of the two-mass chain | Proved |
| 6CB | Band gap with exact edges | Proved for one crystal |
| 6CC | Cobordism classification for materials | Not started |
| 6CD | Real spectrum exactly when *g*² ≤ 1; defective exceptional point | Proved |
| 6CE | Maxwell–Garnett between its constituents; exact Voigt–Reuss difference | Proved |

The theorems named here use only Lean's three standard axioms.

---

## Real-World Implications

**For people who compute topological invariants.** A whole number from a grid is not evidence that the grid is fine enough. The *m* = 5 case is a concrete example with both values proved, and an accepted certificate proves that a named grid is right without trusting the program that proposed it. The certificates here are built for this Haldane model. A rejected certificate decides nothing.

**For metamaterials and photonics.** The mixing-rule statements give a checked reference for the formula and for the simplest bound on it. The sharper bounds used in design work remain to be formalized.

**For phononics.** The chain is a textbook model with every step checked, including that nothing is missing from the spectrum. Matching the masses and spring constant to a real crystal remains a question for the literature.

**For non-Hermitian physics.** The exceptional point is established by comparing two explicit eigenspaces, which avoids needing a Jordan decomposition.

**For formal methods.** Other Lean projects cover overlapping ground, and some go further. One proves in general that a fine enough grid gives the continuum value, without saying how fine. The section "Scope and related formal work" of the draft sets these side by side. No claim of priority is made here.

---

## What Comes Next

- Extend the three Haldane values to whole ranges of the mass by proving that the Chern number is constant while the gap stays open.
- State and prove a bulk–boundary correspondence for a named model.
- Formalize the Wiener and Hashin–Shtrikman bounds.
