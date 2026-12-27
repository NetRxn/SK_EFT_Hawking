# Index of the held finite-history theorems

[`index.tsv`](index.tsv) has one row for each of the 4,884 held theorems of the finite-history
programme (48 modules). None of the held modules is on main. Main has general modules instead,
and the index says for each held theorem what became of it.

**Source.** The proofs are on the branch `codex/frontier-public-baseline-20260913` at commit
`3505b2f8a` (Lean 4.32). They are not on main. Keep that commit reachable: do not delete or rewrite
the branch. (`codex/preserve-wt3-frontier-20261106` points at the same commit today.)

**What archiving means.** It is a judgement about use, not about correctness. The archived
theorems were proved on the branch. They are not ported because, by the reading described
below, each is the setup, a value or a boundary case of a fixed family of systems, and nothing
outside the held modules uses them. Any of them can be brought back by porting it from the
source line in the index.

**What covered means.** A general statement on main has the held statement as an instance. With
a few exceptions the held instances have not been derived again in Lean. The exceptions include
the two-level phase rotation (`FiniteNontracialThermalRotation`) and some schedule identities
(`FiniteDephasingSchedule`).

## Columns

| Column | Content |
|---|---|
| `file`, `line` | position at commit `3505b2f8a` |
| `theorem` | declared name, without its namespace |
| `kind` | `general` (a general library can absorb it), `restatement`, `setup`, `value` or `control` (a negative or boundary case) |
| `status` | see below |
| `topic on main` | modules on main that treat this kind of result in general form |
| `note` | why a general row was not ported, or how a result follows when that is not immediate |

`kind` comes from name rules and the shape of the statement and is right for about four in five.
`topic on main` is assigned per held module or group. It says where to look, not that a
particular theorem there implies the row.

### Results a general library can absorb (2,637)

These statuses come from name rules checked on samples, and each figure is good to about a
fifth. They are not a verdict on the single row.

| Status | Rows | Meaning |
|---|---|---|
| covered on main | 1,125 | instance of a general statement |
| covered on main once example data is supplied | 535 | the same, after supplying the matrices or values of the example |
| in a partly covered group | 853 | the group was sampled and not sorted row by row; `note` gives the share |
| not covered | 124 | readout and lift results for which the name rules found no general statement (113), or which they did not classify (11); some may still follow from main |

### Results of one system, setup and restatements (2,247)

| Status | Rows | Meaning |
|---|---|---|
| archived | 1,702 | not ported |
| archived, no counterpart on main | 7 | not ported, and no counterpart was found on main |
| archived, restatement | 181 | a general result at a fixed depth, or the linearity of a map |
| general, not ported | 13 | the statement, or the fact behind it, is general; `note` says why it was left out |
| on hold, three-level example | 285 | to be rebuilt on the general modules if a paper needs a memory example of dimension three |
| generalized on main | 38 | the general form is in the module named |
| instance of a general statement | 21 | follows from general theorems in the modules named |

## What main still lacks

No paper, formula or test uses these. They are left until something asks for them.

- Rotation combined with readout for the reflected histories: measurement frames that turn with
  the phase, and erasure at a quarter turn. Main has rotated readout only for specific clock and
  timing circuits (`FiniteClockHandReadout`, `OneRecordCoherentDecision`).
- A general treatment of readout after steps that couple system and memory. Main has general
  bounds and worked qubit examples (`FiniteMemoryProcess`, `FiniteMemoryPartialInteraction`,
  `CoherentMemoryProcess`).
- Least readout error for general feedback rules, and compiled control sequences. Main has
  feedback policies (`FiniteStrategyPolicy`) and qubit feedback examples
  (`FiniteAdaptiveReadoutRobustness`).
- Extension maps between histories of different depth on the reconstructed space.
- The smallest invariant subspace around the reachable observables, and the hidden space
  restricted to it.

## The archived rows without a counterpart

- An unequal preparation breaks the symmetry and the positivity of the kernel
  (`three_prepared_not_hermitian`, `three_prepared_not_positive` and the same two names with
  `three_warm`). Main bounds the size of the defect in `FiniteStrategyPreparation` and has no
  example where it occurs. `FiniteProjectiveRepeat` has a related failure, for a measurement
  that does not preserve the state.
- Deleting a measurement differs from not reading its outcome (`repeated_time_deletion_fails`).
  Main has the case where the two agree, `appendedKernel_eq_of_fixed`.
- The half-turn phase kernel is not positive (`half_kernel_not_posSemidef`), and one strategy
  admits no exact lift of a rotation (`binary_no_exact_lift`).

Each is a value for one named system. The list is not guaranteed to be complete.

## How the archive call was checked

- No paper, formula or test on the branch names a held module. Two metadata rows in
  `src/core/constants.py` do: `extendPull_identity` and `eventReadout_count`. Main has neither.
- By the dependency records of the branch, no archived theorem has a direct user outside the 48
  held modules. Six other held theorems do: five about the two-level phase rotation, used by
  `FiniteClockHandReadout` and now on main in `FiniteNontracialThermalRotation`, and
  `attained_dimension_three` (on hold), used by `FiniteQutritPhysicalMemoryExamples`, which is
  only on the branch.
- A second reader tested 40 of the 1,749 theorems first proposed for the archive, drawn at
  random: none had a user, 36 were covered or concerned one system, and 4 had content in general
  form that main lacked.
- Because of those 4, all 1,749 were then read by headline statement, looking for general
  content. That moved 39 rows out of the archive: 26 are now on main in general form or follow from it
  (`FiniteRelaxation`, `FiniteKMSComparison`,
  `FiniteHistoryMoments`), and 13 are marked "general, not ported".
  The other 33 rows marked generalized or instance had been matched to main separately.
- That reading was by statement, not by proof. Numerical values and boundary cases without a
  docstring were judged by name, and long statements were read in part. A general result under a
  specific name could have been missed.
