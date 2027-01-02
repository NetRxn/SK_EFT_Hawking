# Proposed layout for the Lean modules

A proposal for review, part of [issue 1322](https://github.com/NetRxn/SK_EFT_Hawking/issues/1322), which compares it with the alternatives. Nothing has moved.

- [`table.tsv`](table.tsv) gives the old and the new path of every module, at commit `80b77738b`.
- [`propose_layout.py`](propose_layout.py) makes the table from an ordered list of name rules, plus a short list of files placed by what they use. It stops if a module has no place or two modules get the same name.
- [`check_libraries.py`](check_libraries.py) tests the table against the imports and the theorem dependencies, and writes [`links.tsv`](links.tsv), the links that still cross a library boundary in the wrong direction. It fails if a module has no row or a row has no module, so run both scripts again when `main` has moved.

Run both from the repository root.

## Libraries

Several Lake libraries in the one package. `NetRxn` is a working name for the shared root of the file paths.

| Library | Modules | May use | Useful on its own for |
|---|---|---|---|
| `NetRxn.Tools` | 2 | nothing | the atlas attribute and small helpers |
| `NetRxn.Mathematics` | 184 | `Tools` | analysis, probability, number fields, category theory |
| `NetRxn.Topology` | 1201 | `Mathematics` | singular homology, duality, bordism, quadratic forms |
| `NetRxn.QuantumInformation` | 407 | `Mathematics` | channels, diamond norm, entropy, fault tolerance, open systems |
| `NetRxn.QuantumCompiling` | 412 | `QuantumInformation`, `Mathematics` | exact and approximate gate synthesis |
| `NetRxn.Physics` | 653 | all of the above | gravity, field theory, matter, and the results that join the areas |

**File paths and theorem names are separate.** File paths start with `NetRxn`, so they can't clash with another project. Physlib already has a library called `QuantumInfo`. Theorem names in the general libraries use the subject, as Mathlib's do, for example `SingularExcision.x` instead of `NetRxn.SingularExcision.x`.

## What has to change first

At this commit, 28 links from 24 modules take a declaration from a library they may not use. Most are small:

- Eight files take general noise formulas from a graphene file. They belong in a general noise file.
- Four topology files take the phase definition `isingPhase` from an anomaly file.
- Two Rokhlin files end with a remark about Standard Model fermions, which can move up to `Physics`.

Another 7 links are imports with no recorded use. **That doesn't make them unused**, because the records leave out private proofs, tactics and notation. Searching the source gives:

- `PinPlusSectorDomain` does use its import. A private proof there calls `isSelfAdjoint_closure_of_dense_range`, a general statement about symmetric operators that belongs in `Mathematics`, below both files.
- `QuantumFDTFloor` needs its import only to reach the graphene noise file, so it goes with the noise formulas above.
- In the other five no name was found: three import `Basic`, and the others are `SpinRokhlinInterface` and `SymTFT.PinBordism`. Each still needs a build before the import is cut.

Without those cuts, about 440 topology modules would have to sit in `Physics`, because they depend on one of about ten files with such a link.

## How the folders were chosen

- **The dependency graph set the boundaries.** Clusters of modules that use each other's theorems match these libraries better than the old folders do.
- **`Physics` stays one library.** Gravity, field theory and condensed matter use each other's results in both directions, in about 90 places.
- **Thermal states and open systems sit with quantum information**, because they use its channels and repeated measurements, and are used by it. Results for one particular model go to `Physics`, such as `LossyDensityMode`, which applies the DKM transport parameters.
- **A file goes where its subject is, unless its own imports force it higher.** Those files are listed in the script under `RAISED`.
- **A prefix is dropped when the folder already says it.** `SingularRelativeMV` becomes `MayerVietoris.RelativeMV`.

## Please look at these first

1. `PinPlusBordism` and `SolovayKitaev` now have a second level, following a review suggestion and refined from file names and headings. In `SolovayKitaev` the imports between these folders run almost entirely one way. In `PinPlusBordism`, `CharacteristicPairs` and `KirbyTaylor` import each other in both directions (18 and 11 times), so that line may need to move.
2. The five imports with no name found need a build.
3. Some names carry internal codes, such as `Phase6vWave9Close`. They keep their names here and should be renamed or merged when they move.
