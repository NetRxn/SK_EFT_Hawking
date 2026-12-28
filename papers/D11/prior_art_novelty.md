# D11 — Prior Art & Novelty Record

**Bundle:** D11 — Kernel-Verified Topological Band Theory & Metamaterial Substrate
**Compiled:** 2026-07-30 at first content-lift; §1, §3 and §5 replaced 2026-12-27.
**Method:** literature search, public code search (Lean, Rocq, Isabelle, Agda) and direct reading of
the pinned Mathlib and PhysLib sources. The query list and dates are on issue #527.

**Pin:** toolchain `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e5`, PhysLib `75b21373`.

> **Standing rule.** The paper makes no claim of priority. A search that finds nothing is reported as
> a search, with its terms, and never as evidence of absence. Code repositories are part of every
> search.

---

## 1. What exists and what the paper adds

| Topic | Existing formal work (all Lean 4) | What the paper says |
|---|---|---|
| Lattice value = continuum value | `hyllios/lean_dft` `Band.quantization`: every C¹ periodic rank-one projector, all sufficiently fine grids, existential threshold | cited as the general theorem; ours names the grid for one model |
| Haldane Chern number −1 | `google-deepmind/formal-papers-2023`, arXiv:2311.00918: Berry integral and Hall conductance at zero staggered mass, second-neighbour amplitude in (0,1] | not new; ours is at masses 1, 5 and 6 with t = t₂ = 1 |
| Integer Hall conductance, other Chern values | `Kuprel/quantum`; `LionSR/TNLean`; `rdlnmrn/purelib` | cited |
| Chern classes | `TauCetiProject/TauCeti`; `FormalCommons/symplectic-geometry` | cited |
| A named grid certified for a named model; a named grid proved to fail | none found | reported as the outcome of a search |
| Phononic gaps, exceptional points and PT symmetry, Maxwell–Garnett, honeycomb bands | `google-deepmind/formal-papers`: arXiv:2401.06689, 2202.02554, 2206.02926, 2211.09282 | cited; ours are not presented as first formalizations |

The coarse-grid effect is known: the source of the construction estimates a critical mesh size.

---

## 2. Mandatory carve-outs

Each of these is real, adjacent prior art. A novelty claim that omits its
carve-out is an attribution failure.

### C1 — PhysLib `TightBindingChain` (Lean 4)

`Physlib/CondensedMatter/TightBindingChain/Basic.lean` (Joseph Tooby-Smith,
2025, Apache-2.0) **does** formalize a tight-binding chain. Read directly, it
contains: an `N`-site chain with spacing `a > 0`, on-site energy `E0` and
hopping `t`; a localized-state orthonormal basis; the Hamiltonian
`E0·Σ|n⟩⟨n| − t·Σ(|n⟩⟨n+1| + |n+1⟩⟨n|)` with periodic boundary conditions;
`hamiltonian_hermitian`; `BrillouinZone := Set.Ico (-π/a) (π/a)`;
`energyEigenstate k`; `energyEigenvalue k = E0 − 2t·cos(ka)`; and the
time-independent Schrödinger equation.

**What the file covers:** it is **1D, single-band, and gapless**, its Brillouin
zone is a *real interval* — not a torus, not a manifold — and it carries no
multi-band matrix Bloch Hamiltonian, no band gap, no Berry connection or
curvature, no topological invariant, no vector bundle over the BZ, no
honeycomb, no Haldane model, and no non-Hermitian content. This describes that
file only: `PhyslibAlpha` has multi-band Bloch matrices and a honeycomb crystal (§3), and other
libraries have the topological invariants (§1).

**Also:** the only `Berry` string in PhysLib is a bibliography line citing
Berry 1984 next to a solid-angle definition in
`QuantumInfo/States/Pure/BlochSphere.lean`. That is **not** a Berry-phase
formalization — but do not claim PhysLib is silent on Berry either.

### C2 — Cubical Agda synthetic cohomology

Ljungström & Mörtberg, *Computational Synthetic Cohomology Theory in HoTT*
(arXiv:2401.16336; Math. Struct. Comp. Sci. 35, 2025) formalizes cohomology
with arbitrary coefficients, cup products, graded-commutative ring structure,
the Eilenberg–Steenrod axioms, Mayer–Vietoris **and Gysin** sequences, and
the cohomology rings of spheres, the torus, the Klein bottle, the real and
complex projective **planes**, and infinite **real** projective space.
Related: arXiv:2212.04182 (cohomology rings), arXiv:2504.08664 (Steenrod squares).

Its infinite projective space is the real one. It does not contain the cohomology ring of ℂP^∞.

**How the paper uses it.** §4.4 of that development is "The Thom isomorphism and the Gysin
sequence". Its Gysin map is a cup product with a class constructed for each fibration, which plays
the role of an Euler class; the words "Euler" and "Chern" do not occur in it. The paper says this and
draws no conclusion about Chern classes in other assistants: Tau Ceti defines them (§1).

### C3 — Isabelle/HOL winding numbers

Li & Paulson, *Evaluating Winding Numbers and Counting Complex Roots through
Cauchy Indices in Isabelle/HOL* (arXiv:1804.03922): winding numbers, Cauchy
indices, the argument principle, and a decision tactic. This is the nearest
formalized machinery to D11's `NonHermitianWinding` and to any index-theoretic
reading of bulk–boundary. Isabelle's general topology is also strong (all 39
sections of Munkres, 806 results — arXiv:2604.07455; fundamental group via
auto2 — arXiv:1707.04757), though none of it is index theory.

### C4 — Lax–Milgram, pen-and-paper and in Coq (the road not taken)

⚠️ **Corrected 2026-07-31.** This entry previously read "Boldo et al., Lax–Milgram
**in Coq** (arXiv:1607.03618) is the **formalized** backbone…". Both halves were
wrong, and both are the round-1 BLOCKER 1.1 error verbatim — it was fixed in the
`.tex` and in `citations.py` but not propagated here, in the very document the
paper names as its novelty backing.

arXiv:1607.03618 is **Clément & Martin**, *"The Lax–Milgram Theorem. A detailed
proof to be formalized in Coq"* (2016) — a pen-and-paper proof *prepared for*
formalization, not a formalization. The actual Coq development is a separate,
later work: Boldo, Clément, Faissole, Martin & Mayero, *"A Coq formal proof of
the Lax–Milgram theorem"*, CPP 2017, DOI `10.1145/3018610.3018625`. Both were
verified by direct fetch.

That Coq development, together with MathComp-Analysis's Lebesgue integration and
differentiation theorem (arXiv:2403.18229), is the substrate an *analytic*
homogenization route would need.

**Load-bearing scoping consequence.** Two-scale convergence has **not** been
formalized in any ecosystem found. Therefore D11's statement that it
"deliberately avoided the two-scale-convergence route" must **not** be framed
as avoiding an existing formalization — there isn't one. Frame it as an
architectural choice between two equally-unformalized routes, in which the
algebraic path was tractable and the analytic one was not. (Local basis for
the stall: Mathlib has Sobolev *inequalities*, not two-scale convergence, and
PhysLib's `Optics/Basic.lean` docstring reads *"This directory is currently a
place holder"*.)

### C5 — Adjacent Lean periodic-lattice precedent

`LeanLJ` (arXiv:2505.09095) formalizes Lennard-Jones interaction energies under
periodic boundary conditions, matching NIST benchmarks. Not band theory, but
the nearest "periodic lattice in Lean" precedent and worth a one-line citation.
The Lean physics lineage HepLean → PhysLean (arXiv:2405.08863,
arXiv:2505.07939) is HEP-only — CKM matrices, anomaly cancellation, Higgs,
Wick's theorem — with no condensed-matter topology.

---

## 3. What Mathlib *does* have (do not overclaim absence)

Smooth vector bundles and topological fiber bundles (14 files under
`Mathlib/Geometry/Manifold/VectorBundle/`, including `Tangent`, `Riemannian`,
`LocalFrame`, and `CovariantDerivative/{Basic,Torsion,Metric}`); differential
forms with exterior derivative and `d∘d = 0` — **on normed spaces only**, with
the manifold version an explicit in-source TODO; the Poincaré lemma **for
1-forms on convex sets**; the divergence theorem; curve integrals.

**Version-pinning is mandatory.** State Mathlib claims at revision `fc4f59e5` (v4.36.0). That
revision has no string `Chern` other than `Chernoff`, no differential forms on manifolds, no
characteristic classes and no Jordan normal form. PhysLib `75b21373` has Bloch's theorem for general
hopping matrices and the honeycomb crystal in `PhyslibAlpha`; its topological-band module is a
placeholder.

---

## 4. Primary literature (all DOIs verified to resolve)

| Work | Identifier | Verification |
|---|---|---|
| Thouless, Kohmoto, Nightingale & den Nijs, *Quantized Hall Conductance in a Two-Dimensional Periodic Potential*, PRL **49**, 405 (1982) | `10.1103/PhysRevLett.49.405` | DOI resolves; citation string confirmed against the Hasan–Kane RMP bibliography |
| M. V. Berry, *Quantal phase factors accompanying adiabatic changes*, Proc. R. Soc. Lond. A **392**, 45 (1984) | `10.1098/rspa.1984.0023` | DOI resolves; confirmed in Hasan–Kane bibliography |
| F. D. M. Haldane, *Model for a Quantum Hall Effect without Landau Levels*, PRL **61**, 2015 (1988) | `10.1103/PhysRevLett.61.2015` | DOI resolves; confirmed in Hasan–Kane bibliography |
| Fukui, Hatsugai & Suzuki, *Chern Numbers in Discretized Brillouin Zone*, J. Phys. Soc. Jpn. **74**, 1674 (2005) | `arXiv:cond-mat/0503172`; `10.1143/JPSJ.74.1674` | **Strongest** — arXiv abstract page fetched directly; title, all three authors, and journal-ref confirmed |
| J. C. Maxwell Garnett, *Colours in metal glasses and in metallic films*, Phil. Trans. R. Soc. Lond. A **203**, 385 (1904) | `10.1098/rsta.1904.0024` | DOI resolves |
| Hashin & Shtrikman, *A Variational Approach to the Theory of the Effective Magnetic Permeability of Multiphase Materials*, J. Appl. Phys. **33**, 3125 (1962) | `10.1063/1.1728579` | DOI resolves |
| Hashin & Shtrikman, *A variational approach to the theory of the elastic behaviour of multiphase materials*, J. Mech. Phys. Solids **11**, 127 (1963) | `10.1016/0022-5096(63)90060-7` | DOI resolves |

⚠ **Attribution, corrected 2026-07-31 (D11 Stage-13 round-7 finding 5.4).** An
earlier version of this note read "for the Maxwell–Garnett *permittivity* formula
cite the 1962 paper, not the 1963 elastic one … the 1963 paper is the correct
citation for the Voigt/Reuss/Hashin–Shtrikman *elastic* bounds." Both halves were
wrong. The correct attributions are:

- **Maxwell–Garnett mixing formula** → Maxwell Garnett 1904 (`10.1098/rsta.1904.0024`),
  which is what the paper cites. Hashin–Shtrikman 1962 is a variational-bounds paper,
  not the mixing rule.
- **Hashin–Shtrikman 1962** → the electromagnetic variational bounds;
  **Hashin–Shtrikman 1963** → the elastic ones. Neither family is formalized in this
  bundle (see §5 of the draft and `EffectiveMediumBounds.lean`).
- **Voigt (arithmetic, iso-strain) average** → Voigt 1889;
  **Reuss (harmonic, iso-stress) average** → Reuss 1929. They are not Hashin &
  Shtrikman's; HS 1963's contribution is the strictly tighter elastic pair.

Supporting: F. Bloch, Z. Physik **52**, 555 (1929); Hasan & Kane,
*Colloquium: Topological Insulators*, RMP **82**, 3045 (2010)
(arXiv:1002.3895) — used as the verification source for three of the above.

---

## 5. Honest coverage gaps — read before asserting any absence

1. **Isabelle, Rocq and Agda** were searched by keyword only. The AFP entry `Jordan_Normal_Form`
   (Thiemann and Yamada, 2015) exists and is cited.
2. **The external Lean repositories** are known from search excerpts and READMEs. None was rebuilt.
3. **HOL4 and PVS have the weakest coverage in this survey.** Neither publishes
   much on arXiv. Nothing relevant was found, but confidence is materially
   lower than for Lean/Agda/Coq. Soften to *"we are not aware of"* rather than
   *"there is no"* for those two specifically.
4. **Negative results are bounded by query coverage**, and large collections of machine-written
   formalizations change quickly. Repeat the search before submission.
5. **APS pages return HTTP 403 to automated fetches.** For TKNN and Haldane,
   verification was (a) DOI registration and resolution to APS, and (b) the
   full citation string read from the Hasan–Kane RMP PDF bibliography. The APS
   landing pages themselves were never fetched.

No prompt-injection attempts or anomalous content were encountered in any
fetched page; all URLs were constructed from arXiv IDs and DOIs rather than
lifted from page content.

---

*Companion to `papers/D11/paper_draft.tex`. Consumed by
`skeft-qa:claims-reviewer` and the Stage-13 adversarial reviewer via the D11
anchor block in `docs/agents/claims-reviewer-bundle-prompts.md`.*
