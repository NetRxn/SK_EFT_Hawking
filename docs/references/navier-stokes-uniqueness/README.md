# Navier–Stokes Lean library

The 67 modules under `lean/NavierStokes/` come from
[OpenAI's NavierStokesAndEuler repository at f9e8bc5](https://github.com/openai/NavierStokesAndEuler/tree/f9e8bc5b38b6e212696e8a30e3e91517af887bbd).
They are the import closure of two uniqueness theorems:

- `NavierStokes.PeriodicUniqueness.classical_uniqueness_on_Icc`, for periodic flows;
- `NavierStokesR3.WholeSpaceUniqueness.classical_uniqueness_on_Icc`, for a compactly
  supported reference flow on R³ and a finite-energy competitor.

Both concern smooth classical flows at unit viscosity on a bounded time interval, under
explicit initial data, smoothness, divergence and common forcing hypotheses. Neither gives
global existence or weak-solution uniqueness. `ProblemStatement.candidateStatement` remains
an open existence proposition.

The [manifest](source-manifest.json) records every original hash and every port edit. The
[Apache 2.0 license](LICENSE) is preserved verbatim. Edited files say so in their first lines.

## Why the source is vendored

Upstream pins Lean 4.34.0-rc2 and also requires Comparator, so it cannot be a Lake dependency of a
project on a different Lean and Mathlib. The Euler, Comparator and challenge modules are left out.

## The port

Most edits supply measurability facts. In current Mathlib `eLpNorm` is infinite for a
nonmeasurable function, and `MemLp` is no longer a pair. Others give an integrand explicitly
where elaboration would otherwise time out. Every upstream statement is preserved except one
internal helper: `WeightedInterpolation.eLpNorm_le_rpow_mul` gains the hypothesis that its
left-hand function is measurable, which that definition of `eLpNorm` makes necessary.

## Building and updating

Run `lake build NavierStokes` from `lean/`. The library keeps upstream `autoImplicit = true`
and uses the project's own toolchain and Mathlib pins. A toolchain or Mathlib change must
rebuild it. When a file changes, update its `port_sha256` and its note in the manifest.
