# Navier–Stokes and Euler source intake — 2026-09-11

The September 11, 2026 intake inspected a pinned external Lean corpus and
assessed possible reuse; it did not adapt any upstream theorem into the project.
The historical [verification record](../audits/2026-09-11-navier-stokes-intake/RESULTS.md) separates
source inspection, compiler checks, independent checking and scientific acceptance.

The current source integration is the [curated uniqueness library](navier-stokes-uniqueness/README.md)
with its [source manifest](navier-stokes-uniqueness/source-manifest.json).
It uses the same upstream revision as the September intake, but ports only the
67-module closure of two classical uniqueness theorems to the project toolchain.
The upstream breakdown targets, Euler corpus, Comparator and challenge modules
are not integrated. This document records the intake, not a claim of a current
project build of those targets.

## Source and exact scope

The [upstream repository](https://github.com/openai/NavierStokesAndEuler/tree/f9e8bc5b38b6e212696e8a30e3e91517af887bbd)
contains the Lean source accompanying OpenAI's September 8, 2026
[Navier–Stokes announcement](https://openai.com/index/navier-stokes-solution/),
[Navier–Stokes paper](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf)
and [Euler paper](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
This intake inspects source; it is not a full manuscript review or prize adjudication.
Upstream `formalization.yaml` labels its review status `self-assessed`.

| Declaration | Statement boundary |
|---|---|
| `NavierStokes.Comparator.navier_stokes_breakdown_R3` | For every positive viscosity, there exist admissible initial data **and smooth forcing** with no global smooth solution satisfying the stated finite-energy conditions. |
| `NavierStokes.Comparator.navier_stokes_breakdown_periodic` | The corresponding existential forced breakdown statement for spatially periodic flow. |
| `Euler.euler_breakdown_R3` | There exist initial data with no global smooth bounded-energy **unforced Euler** solution. |
| `Euler.exists_compact_smooth_euler_singularity` | A nonzero compact smooth initial datum, positive finite maximal lifespan in the stated Sobolev class, bounded energy before that time, and divergence of the specified C1/vorticity quantities. |

The first pair appears in `NavierStokes/ComparatorSolution.lean`; the second in
`Euler/Solution.lean`. Forced Navier–Stokes breakdown neither proves nor refutes
unforced Navier–Stokes global regularity. Euler has zero viscosity and is a
separate equation. An existential counterexample is not a statement that generic
physical fluid flows develop singularities.

Upstream's whole-space `ComparatorDefinitions.lean` requires both pointwise-in-time
`MemLp (‖v · t‖) 2` and a uniformly bounded integral of squared speed. Keep both:
Lean's totalized Bochner integral does not make an integral bound alone a proof of
integrability. Smoothness and PDE time derivatives are formulated on `t ≥ 0`.

## Reusable analysis, with the remaining bridges

Paths below are relative to the pinned external source. These were source-backed
candidates at intake; the current uniqueness library includes the classical
uniqueness declarations under their documented hypotheses. The other entries
remain potential reuse paths, not established new project capabilities.

| Upstream candidate | Potential public use | Required mathematical bridge |
|---|---|---|
| `NavierStokes.NilpotentVolterra.regularPrimitive_integratingFactor`, `regularPrimitive_hasDerivAt_zero`, `regularPrimitive_norm_le` in `NavierStokes/NilpotentVolterra.lean` | Radial regularity for continuum-fluid or WKB calculations; an integral inverse remains meaningful at the axis. | Identify the actual radial operator, function space, regularity and boundary data of a project consumer. The variable here is radial; a temporal memory-kernel application needs a separate equation. |
| `NavierStokesR3.WholeSpaceUniqueness.classical_uniqueness_on_Icc` in `NavierStokes/R3/WholeSpaceUniqueness.lean` | Classical-fluid comparison/uniqueness infrastructure. | Carry exact smoothness, PDE, compact-candidate-support and competitor-energy hypotheses. This is not arbitrary weak-solution uniqueness. |
| `EulerSobolevHeat.heatKernel_bound`, `parabolicKernelBound_integrable` in `Euler/SobolevHeatKernel.lean` | A genuine smoothing-estimate template for a future continuum PDE layer. | Cylinder Sobolev spaces are not whole-space L3 or a BEC fluctuation space; establish the domain/norm/operator identification. |
| `EulerSobolevPointEvaluation.representative_ae`, `representative_bound`, `pointEvaluation` in `Euler/SobolevPointEvaluation.lean` | Connect Sobolev equivalence classes to pointwise classical fields. | Match measure, cylinder domain, derivatives and representative independence. |
| `EulerOrdinarySobolev.Evolution.kineticEnergy_conserved` in `Euler/OrdinaryEulerKineticEnergy.lean` | A continuum conservation baseline adjacent to scalar transport identities in `lean/SKEFTHawking/DiracFluidSK.lean`. | Classical incompressible Euler is not charged/conformal dissipative Dirac-fluid EFT. It supplies no transport coefficient or EFT-validity theorem. |

A useful first adapter candidate is the regular Volterra inverse: it has an
explicit operator, an axis value and a norm bound that a concrete radial consumer
could use. Full blowup-construction import is unnecessary for that experiment.
Acceptance would require a real consumer, exact hypothesis mapping, compilation
on the chosen toolchain, transitive axiom inspection and independent review.

## Integration boundary

The historical intake used a submodule and isolated Lean 4.34.0-rc2 checkout.
That topology is not the current integration. The curated source manifest and
[license](navier-stokes-uniqueness/LICENSE) own the current vendored subset and
its port edits. The [historical audit](../audits/2026-09-11-navier-stokes-intake/RESULTS.md)
retains the separate upstream build evidence. A future adapter outside the
curated closure requires its own hypothesis mapping, current-toolchain checks
and independent review; no compiled artifact crosses toolchain boundaries.
