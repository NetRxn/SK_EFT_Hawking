# Lattice gauge theory and Dobrushin uniqueness

The modules under `lean/SKEFTHawking/MarkovSemigroups/` and
`lean/SKEFTHawking/LatticeGauge/` are ported from three Apache-2.0 repositories by
Michael R. Douglas; the upstream git history also credits Fred Rajasekaran.

| Location | Upstream | Commit |
|---|---|---|
| `LatticeGauge/` | [`mrdouglasny/lgt`](https://github.com/mrdouglasny/lgt/tree/b8793ccf6a51e00e9e2b1685ba191b8626e37137) | `b8793ccf6a51e00e9e2b1685ba191b8626e37137` |
| `MarkovSemigroups/NearestNeighbor/TensorGibbsSpec.lean`, `TensorDobrushin.lean` | the same `lgt` commit, directory `LGT/Bridge/` | `b8793ccf6a51e00e9e2b1685ba191b8626e37137` |
| `MarkovSemigroups/` otherwise | [`mrdouglasny/markov-semigroups`](https://github.com/mrdouglasny/markov-semigroups/tree/acf649108ea2222f4a8544a2782f448cb502492a) | `acf649108ea2222f4a8544a2782f448cb502492a` |
| `LatticeGauge/Lattice/Sites.lean`; `AsymLatticeSites` and its instance in `Lattice/CellComplex.lean` | [`mrdouglasny/gaussian-field`](https://github.com/mrdouglasny/gaussian-field/tree/dc2b3b8378b2b7e33eaa8b61d6e943de11ff3f33) | `dc2b3b8378b2b7e33eaa8b61d6e943de11ff3f33` |

Twelve modules that extend the port were written in this repository: `MarkovSemigroups/Compat.lean`,
`MarkovSemigroups/Dobrushin/Comparison.lean`, `MarkovSemigroups/Dobrushin/Sweep.lean`,
`MarkovSemigroups/Dobrushin/SingleSiteUpdate.lean`,
`MarkovSemigroups/Dobrushin/FiniteDependence.lean`,
`MarkovSemigroups/Dobrushin/UniquenessTheorem.lean`,
`MarkovSemigroups/Dobrushin/InfinitePairs.lean`,
`MarkovSemigroups/NearestNeighbor/CovarianceDecay.lean`,
`MarkovSemigroups/NearestNeighbor/ConditioningDecay.lean`,
`LatticeGauge/UnitaryStrongCouplingDecay.lean`,
`LatticeGauge/CompactGroupStrongCouplingDecay.lean` and `ClassicalIsingDecay.lean`. The chain
lemma `condDist_cylinder_eq_of_agree_on_zero_influence` in `CovarianceDecay.lean` restates
an argument from upstream `LGT/MassGap/StrongCoupling.lean` for a general specification.
`UnitaryStrongCouplingDecay.lean` and `CompactGroupStrongCouplingDecay.lean` also adapt proof
steps and statements from that upstream file. Later files in `LatticeGauge/` without a port
header are also original to this repository and are not listed here or in the manifest.

The [manifest](source-manifest.json) records the upstream path and hash and the ported
hash of every ported module. The [Apache 2.0 license](LICENSE) is the `lgt` copy, verbatim.
`markov-semigroups` carries the same text with minor wording variants, and
`gaussian-field` the short Apache-2.0 grant that refers to the canonical text. None of
the three repositories ships a `NOTICE` file. Each ported file keeps its copyright
header and names its source file and commit in its first lines.

## What the theorems say

- `SKEFTHawking.LatticeGauge.unitary_strongCoupling_decay_uniform`: for Wilson lattice
  gauge theory with gauge group `U(n)`, `n ≥ 1`, on the periodic lattice `(Z/N)^d`,
  `N ≥ 3`, `d ≥ 2`, at
  `0 < β < 1/(32 n (d-1))`, the connected two-point function of plaquette observables
  decays exponentially in the plaquette distance, with a rate and prefactor that depend
  on `(n, d, β)` and not on `N`. The measure is built from Haar measure on `U(n)`.
- `SKEFTHawking.LatticeGauge.compactGroup_strongCoupling_decay_uniform`: the same statement
  for any compact second-countable Hausdorff topological group with a continuous
  `n`-dimensional representation whose real trace lies in `[-n, n]`, and
  `specialUnitary_strongCoupling_decay_uniform`: its instance for `SU(n)` with Haar
  measure. The window and constants are those of `U(n)`. For a general group the
  reference measure is any probability measure supplied through `HasHaarProbability`;
  for `SU(n)` it is the normalised Haar measure.
- `SKEFTHawking.MarkovSemigroups.TensorGibbs.covariance_decay`: the same kind of bound
  for any nearest-neighbour finite-spin model on a finite graph of bounded degree under
  Dobrushin's condition.
- `SKEFTHawking.ClassicalIsing.ising_spin_covariance_decay`: the zero-field Ising model
  on any finite connected graph of maximum degree `Δ`, for `K ≥ 0` with
  `Δ (1 - exp(-4K)) < 1`.
- `SKEFTHawking.MarkovSemigroups.TensorGibbs.conditioning_decay` and
  `SKEFTHawking.ClassicalIsing.ising_conditioning_decay`: in the same regime, fixing the
  spins on a set `N` of sites changes the probability of any event at a site `y` by at
  most `∑_{x ∈ N} α^dist(y,x) / (1 - α)`, hence by at most `|N| α^r / (1 - α)` when `N`
  is at distance at least `r` (`conditioning_decay_of_far`). The bound is useful only where `|N| α^r` is small.
- `SKEFTHawking.MarkovSemigroups.dobrushin_uniqueness`
  (`Dobrushin/UniquenessTheorem.lean`): a finite range specification under Dobrushin's
  condition has at most one Gibbs measure, on any site set and any measurable spin space.
  It does not prove existence, decay or a mass gap. On a finite site set
  `gibbs_unique_of_fintype` gives the same conclusion without the condition.
  `Dobrushin/InfinitePairs.lean` applies it to infinitely many interacting pairs of spins.

Except for the last item, these are fixed-lattice statements in the strong-coupling (high-temperature) regime, the
regime of Dobrushin uniqueness. They involve no continuum limit, no weak coupling and no
spectral gap of a transfer operator. The lattice gauge result is not the continuum
Yang–Mills mass gap. The Ising window is far from the critical temperature.

## Why the source is vendored

Upstream pins Lean and Mathlib v4.30.0, so it cannot be a Lake dependency of a project on
v4.36.0. Only what the theorems above need is taken: the import closure of
`LGT.MassGap.StrongCoupling`, and the two nearest-neighbour modules of `LGT/Bridge/`.
Left out are the rest of `LGT/Bridge/` (`ScaleTransfer.lean`, which has unfinished
proofs, and `O3MassGap.lean`), the upstream libraries the closure does not reach
(`hille-yosida`, `spectral-positivity`), the nuclear-space development of
`gaussian-field`, and the files of `markov-semigroups` that declare axioms.

## The port

No retained upstream statement or definition is changed. The edits are:

- Mathlib v4.30.0 to v4.36.0: renamed lemmas, explicit measurability arguments where
  Mathlib now asks for them, and `congr` steps on integrals replaced by explicit
  congruence lemmas.
- Declarations are placed in `SKEFTHawking.MarkovSemigroups` and
  `SKEFTHawking.LatticeGauge`. Mathlib v4.36.0 has its own `MeasureTheory.tvDist`; the
  upstream supremum-based `tvDist` is kept under the namespace and the two are not
  identified here.
- Imports are consolidated to `import Mathlib`.
- Every `set_option maxHeartbeats` is removed; the proofs elaborate within the default limit.
- The concrete lattice-distance checks use `decide` in place of native evaluation.
- `Dir2D` has a hand-written `Fintype` instance in place of `deriving`.
- `haveI` and `letI` on propositions are `have` and `let`.
- Comments that named an unfinished-proof placeholder are reworded where the step is
  proved. Comments in `Uniqueness.lean`, `YMSpec.lean`, `YMDobrushin.lean` and
  `DobrushinVerification.lean` that derived decay or a mass gap from uniqueness are
  corrected. Other upstream commentary is kept verbatim.
- `AsymLatticeSites` is inlined in `Lattice/CellComplex.lean`, which removes the dependency
  on the torus development of `gaussian-field`.
- `influenceCoeff_self_eq_zero` and `influenceCoeff_le_indicator` in
  `NearestNeighbor/TensorDobrushin.lean` are public; upstream marks them private.
- `dobrushin_correlation_decay` and `dobrushin_existence` are removed from
  `Dobrushin/Uniqueness.lean`. Upstream states each with its conclusion as a hypothesis,
  and nothing in the closure uses them. `dobrushin_uniqueness` and `tvDist_contraction` are
  removed for the same reason: their hypothesis `hMargToFull` is equivalent to uniqueness.
  The name `dobrushin_uniqueness` now belongs to the theorem in
  `Dobrushin/UniquenessTheorem.lean`, which has no such hypothesis. The covariance
  bounds are proved in `Dobrushin/CovarianceBoundMultisite.lean`;
  `Dobrushin/NeumannSeries.lean` proves decay of the influence series.
- `MarkovSemigroups/Compat.lean` restates one lemma name that Mathlib v4.36.0 dropped.

## Reading the upstream wording

- Upstream comments and some theorem names (`dobrushin_coupling_axiom`,
  `dobrushin_coupling_axiom_compact`, "tower-property axiom") use the word "axiom" for
  results that were once assumed. Every one of them is a theorem here; no ported module
  declares an axiom.
- Upstream uses "mass gap" (`ym_mass_gap_*`, the `MassGap/` directory) for exponential
  decay of the plaquette two-point function on a fixed finite lattice at strong coupling.
- The four `dobrushin_correlation_decay_*` theorems in `Dobrushin/NeumannSeries.lean` are
  conditional: each takes an explicit bridge hypothesis (`hCov`). The covariance theorems above go
  through `Dobrushin/CovarianceBoundMultisite.lean` and do not assume it.
- Apart from the corrections listed above, upstream commentary is retained, including remarks about work in progress, notes on
  tool-assisted review, and references to upstream planning files that are not vendored
  (`PLAN_B2.md`, `PLAN_PHASE3.md`). Where a comment and the code disagree, the code and
  this file govern.
- The ported files declare their own Borel `MeasurableSpace` and `BorelSpace` instances
  on `Matrix.unitaryGroup (Fin n) ℂ`. Mathlib also provides subtype instances there. They
  are equal but not definitionally equal, and the theorems are stated with the ported
  ones. A file that mixes these modules with Mathlib measure lemmas on the unitary group
  must mind which instance is in scope.

## Building and updating

From `lean/`, `lake build SKEFTHawking.LatticeGauge.UnitaryStrongCouplingDecay
SKEFTHawking.ClassicalIsingDecay
SKEFTHawking.LatticeGauge.CompactGroupStrongCouplingDecay
SKEFTHawking.MarkovSemigroups.NearestNeighbor.ConditioningDecay
SKEFTHawking.MarkovSemigroups.Dobrushin.InfinitePairs` builds the results above. When a ported file changes,
update its `port_sha256` in the manifest.
