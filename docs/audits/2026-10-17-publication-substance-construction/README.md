# Hand constructions and their reviews

The constructions here are manual mathematics. They are neither Lean proofs nor measurements.
Files are kept as written, so a status line inside one describes the date it was written.

`reviews/` holds the independent review of a construction under the same file name. A hash
quoted in a review names the version it read; status lines may have changed since.
`PLATFORM_NONLINEAR_PUMP_TAIL_ORIGINAL.md` there asks for a correction that the construction
now has. `PLATFORM_NONLINEAR_PUMP_TAIL.md` is the current verdict.

Among the constructions added from the October branch, nine have no file there.

These five record an accepted review by its hash, but the review text is not in this repository:

- `ADW_EXACT_AUXILIARY_IDENTITY.md`
- `E1_ACOUSTIC_PHONON_BATH.md`
- `E1_DYNAMIC_DARK_RESERVOIR.md`
- `E1_MODULATED_PHOTOCURRENT.md`
- `E1_QUADRATIC_QUANTUM_NOISE.md`

These two record none, but another note's review names their current version as reviewed:

- `ADW_REGULATED_SCALAR_MINIMUM.md`, in `reviews/ADW_RATIONAL_RESIDUAL_ENCLOSURE.md`
- `PLATFORM_PUMP_CUTOFF_AND_BEC_PAIR.md`, in `reviews/PLATFORM_NONLINEAR_PUMP_TAIL_ORIGINAL.md`

These two have no recorded review. Get one before a paper relies on them:

- `L1_REGULATED_SCALAR_BUBBLE.md`
- `SHARED_DISPERSIVE_PROFILE.md`

Lean may since have proved work that a note calls open, so search before starting on it.
For example, `bp_converges_on_forest` in `BeliefPropagationForest.lean` and
`normalized_variableBelief_eq_global_marginal` in `BeliefPropagationProbability.lean` now
prove the forest theorems that `B2_FOREST_RANK_EXACT_MARGINALS.md` lists as future work.
