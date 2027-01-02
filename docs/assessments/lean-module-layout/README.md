# Proposed layout for the Lean modules

A proposal for review, part of [issue 1322](https://github.com/NetRxn/SK_EFT_Hawking/issues/1322). Nothing has moved.

- [`table.tsv`](table.tsv) gives the old and the new path of every module, at commit `80b77738b`.
- [`propose_layout.py`](propose_layout.py) makes the table from an ordered list of name rules. To change where a file goes, change a rule and run it again. New modules are picked up the same way. It stops if a module has no place or two modules get the same name.

`NetRxn` is a working name for the new root.

## Top folders

| Folder | Modules |
|---|---|
| `Mathematics` | 1307 |
| `QuantumInformation` | 732 |
| `QFT` | 233 |
| `Relativity` | 169 |
| `CondensedMatter` | 132 |
| `StatisticalMechanics` | 92 |
| `CategoryTheory` | 82 |
| `AnalogGravity` | 32 |
| `Cosmology` | 29 |
| `QuantumMechanics` | 24 |
| `Meta` | 22 |
| `FluidDynamics` | 5 |

## How the folders were chosen

- **Names follow Physlib and Mathlib** where they have a folder for the subject.
- **A file goes where its subject is, not where it is used.** I read the first heading of most modules outside the large families, and sorted the rest by name.
- **Mathematics should not import physics.** In this layout it does so in 25 places. Some of those files probably belong elsewhere, and the others need a small split. The physics folders still import each other in both directions.
- **A prefix is dropped when the folder already says it.** `SingularRelativeMV` becomes `SingularHomology.RelativeMV`.

## Please look at these first

1. `SingularHomology`, `PinPlusBordism`, `Networks` and `SolovayKitaev` are still very large. They need a second level from someone who knows them.
2. `FKLW` becomes `QuantumInformation/GateSynthesis`, split by gate set.
3. `SymTFT` is split: the bordism and projective-space files go to `Mathematics/Manifolds/Bordism`, the rest stay in `QFT/SymTFT`.
4. Everything about tetrads and the ADW model is in `Relativity/TetradCondensate`. It could also sit under `QFT`.
5. Some names carry internal codes, such as `Phase6vWave9Close`. They keep their names here and should be renamed or merged when they move.
