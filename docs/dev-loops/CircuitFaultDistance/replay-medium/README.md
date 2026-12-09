# Medium circuit replay checkpoint

These experiments accompany [issue #249](https://github.com/NetRxn/SK_EFT_Hawking/issues/249) and use the public checker merged in [PR #250](https://github.com/NetRxn/SK_EFT_Hawking/pull/250). Use the repository's pinned Lean 4.32.0 and Mathlib revision `81a5d257`.

Both signature pools have kernel-checked short and star branches. The normalized schedules have weight-five logical witnesses. Complete medium matching and the whole-schedule original-source refinement remain open. The eight-first-endpoint X matching window is a timing experiment with a local receipt.

## Inputs

Save the two pinned challenge files as `qec_30_10_5_x.stim` and `qec_30_10_5_z.stim` in one input directory. Their Git blob IDs are `e779021b54bd3d464bfcc191ca8b2ac6407fd4a8` and `52ade463b4d6b1bcd3d3c66033da28f971961759`. The scripts check both IDs and the generated signature digests.

Run the following from the repository root after building Lean. Set `inputs` to the absolute path containing the two circuit files. Keep the generated files outside the tracked checkout.

```sh
scripts="$PWD/docs/dev-loops/CircuitFaultDistance/replay-medium"
work="$inputs/medium-replay"
mkdir -p "$work/explicit-star-kernel-chunks" "$work/short-kernel-chunks"
python "$scripts/circuit_sparse_four_inputs.py" "$inputs" "$work"
python "$scripts/independent_forward_ordered.py" "$inputs" "$work"
python "$scripts/reverse_source_signatures.py" "$work"
python "$scripts/generate_explicit_star_proof_data.py" "$work" "$work"
python "$scripts/generate_short_signature_ranges.py" "$work"
python "$scripts/generate_circuit_forward_witness.py" "$inputs" "$work"
cp "$scripts"/CircuitFaultExplicitLinearStarReplay.lean "$scripts"/ExplicitStarShardAppend.lean "$work/"
cp "$scripts"/AssembleMedium?StarCertificate.lean "$work/"
cp "$scripts"/VerifiedMedium?StarBranch.lean "$work/explicit-star-kernel-chunks/"
cp "$scripts"/ShortSignatureRanges.lean "$work/short-kernel-chunks/"
```

From `lean/`, run the following inside `lake env bash` with the same `scripts` and `work` values exported.

```sh
export LEAN_PATH="$work/explicit-star-kernel-chunks:$work/short-kernel-chunks:$work:$LEAN_PATH"
for unit in CircuitFaultExplicitLinearStarReplay ExplicitStarShardAppend; do
  lean --root="$work" -o "$work/$unit.olean" "$work/$unit.lean"
done
lean --root="$work/short-kernel-chunks" -o "$work/short-kernel-chunks/ShortSignatureRanges.olean" "$work/short-kernel-chunks/ShortSignatureRanges.lean"
for basis in X Z; do
  for unit in "Medium${basis}ExplicitStarData" "Assemble${basis}StarCertificate"; do
    lean --root="$work" -o "$work/$unit.olean" "$work/$unit.lean"
  done
  lean "$work/Medium${basis}TypedWeightFive.lean"
  python "$scripts/replay_short_signature_ranges.py" "$work/short-kernel-chunks" "$basis"
  python "$scripts/replay_explicit_star_chunks.py" "$basis" "$work/explicit-star-kernel-chunks"
done
```

Run `rescue_explicit_star_blocks.py BASIS WORK BLOCK...` for any timed-out star blocks after the first replay finishes. The rescue checks both halves against the full pool and assembles the original block theorem. The original Z replay needed blocks 7, 8, 12, 13, 17 and 18 split. Then run `lean "$work/explicit-star-kernel-chunks/VerifiedMediumXStarBranch.lean"` and its Z counterpart to audit both final theorems.

`PackedSourceContractCoverage.lean`, `MediumLowerBoundComposition.lean` and `BackwardLinearBitChecks.lean` are standalone experiments on the pinned environment. `MatchingBucketChunksTail.lean` and `ForwardChunksTail.lean` append to scratch copies of their corresponding project modules so they can refer to private implementation helpers. Whole-schedule source replay and global matching are the remaining proof obligations.
