# Index of the held finite-history theorems

[`index.tsv`](index.tsv) lists 2,066 theorems of the finite-history programme that are not on
main: 1,710 archived, 13 with general content that was not ported, 285 on hold, and 58 whose
content main has in general form.

**Source.** The proofs are on the branch `codex/frontier-public-baseline-20260913` at commit
`3505b2f8a` (Lean 4.32). That branch is the only copy. It must not be deleted, and its history
must not be rewritten.

**What archiving means.** It is a judgement about use, not about correctness. The archived
theorems were proved on the branch. They are not ported because, by the reading described
below, each is the setup, a value or a boundary case of a fixed family of systems, and nothing
outside the held modules uses them. Any of them can be brought back by porting it from the
source line in the index.

## Columns

| Column | Content |
|---|---|
| `file`, `line` | position at commit `3505b2f8a` |
| `theorem` | declared name, without its namespace |
| `kind` | `setup`, `value` or `control` (a negative or boundary case) |
| `status` | see below |
| `topic on main` | modules on main that treat this kind of result in general form |
| `note` | why a general row was not ported, or how a result follows when that is not immediate |

`kind` comes from name rules and the shape of the statement and is right for about four in five.
`topic on main` is assigned per held module. It says where to look, not that a particular theorem
there implies the row.

| Status | Rows | Meaning |
|---|---|---|
| archived | 1,703 | not ported |
| archived, no counterpart on main | 7 | not ported, and main is known to lack the result in any form |
| general, not ported | 13 | the statement is general; `note` says why it was left out |
| on hold, three-level example | 285 | to be rebuilt on the general modules if a paper needs a memory example of dimension three |
| generalized on main | 38 | the general form is in the module named |
| instance of a general statement | 20 | follows from general theorems in the modules named |

## The rows without a counterpart

- An unequal preparation breaks the symmetry and the positivity of the kernel
  (`three_prepared_*`, `three_warm_*`). Main bounds the size of the defect in
  `FiniteStrategyPreparation` and has no example where it occurs.
- Deleting a measurement differs from not reading its outcome (`repeated_time_deletion_fails`).
  Main has the case where the two agree, `appendedKernel_eq_of_fixed`.
- The half-turn phase kernel is not positive (`half_kernel_not_posSemidef`), and one strategy
  admits no exact lift of a rotation (`binary_no_exact_lift`).

Each is a value for one named system. The list is not guaranteed to be complete.

## How the archive call was checked

- No paper, formula or test on the branch names a held module. Two metadata rows in
  `src/core/constants.py` do: `extendPull_identity` and `eventReadout_count`. Main has neither.
- By the dependency records of the branch, five archived theorems have a direct user outside the
  held modules, all in `FiniteThreeLevelAppendedMemory`, which is also only on the branch.
- A second reader tested 40 archived theorems drawn at random: none had a user, 36 were covered or
  concerned one system, and 4 had content in general form that main lacked.
- Because of those 4, the archived theorems of all 45 held modules were then read by headline
  statement, looking for general content. That moved 39 rows out of the archive: 26 are now on main
  in general form or follow from it (`FiniteRelaxation`, `FiniteKMSComparison`,
  `FiniteHistoryMoments`), and 13 are marked "general, not ported".
- That reading was by statement, not by proof. Numerical values and boundary cases without a
  docstring were judged by name, and long statements were read in part. A general result under a
  specific name could have been missed.
