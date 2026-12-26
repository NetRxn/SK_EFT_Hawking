# Hand constructions and their reviews

The constructions here are manual mathematics. They are neither Lean proofs nor measurements.
Files are kept as written, so a status line inside one describes the date it was written.

`reviews/` holds the independent review of a construction under the same file name.
Among the constructions added from the October branch, nine have no file there.

These five record an accepted review by its hash, but the review text is not in this repository:

- `ADW_EXACT_AUXILIARY_IDENTITY.md`
- `E1_ACOUSTIC_PHONON_BATH.md`
- `E1_DYNAMIC_DARK_RESERVOIR.md`
- `E1_MODULATED_PHOTOCURRENT.md`
- `E1_QUADRATIC_QUANTUM_NOISE.md`

These four record no accepted review. Get one before a paper relies on them:

- `ADW_REGULATED_SCALAR_MINIMUM.md`
- `L1_REGULATED_SCALAR_BUBBLE.md`
- `PLATFORM_PUMP_CUTOFF_AND_BEC_PAIR.md`
- `SHARED_DISPERSIVE_PROFILE.md`

`B2_FOREST_RANK_EXACT_MARGINALS.md` lists native forest and marginal theorems as future work.
Lean now proves them: `bp_converges_on_forest` in `BeliefPropagationForest.lean` and
`normalized_variableBelief_eq_global_marginal` in `BeliefPropagationProbability.lean`.
