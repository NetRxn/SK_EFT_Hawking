/-
Copyright (c) 2026 John Roehm. All rights reserved.

# Phase 6u Wave 5 — Generic Solovay-Kitaev length bound

The Phase 6t `SolovayKitaevLengthBound.skLength_at_skLevel_polylog_le`
theorem is ALREADY alphabet-agnostic: it bounds the level-`n` word
length in terms of `skLengthBaseCase`, `skBalancedDecompCost`,
`skLengthConst`, and `skLengthExponent`, all of which are alphabet-
independent constants chosen conservatively to bound ANY alphabet's
SK recursion structure (5 sub-calls per level with constant per-step
cost).

This module re-exports the existing length bound under the generic
naming convention used by Wave 6's bundled-strict headline, and
documents the alphabet-independence.

## Per-alphabet constant calibration

The existing constants:
  - `skLengthBaseCase := 100`: the value at which the recurrence for
    `skLength` starts. It is a parameter of the recurrence and not a
    proved bound on the words of a base finder. For Clifford+T at the
    accuracy `2 ε₀` at least 117 letters are needed
    (`CliffordTBaseLength.cliffordT_base_length_ge`), so 100 is too small
    there. Use the recurrence started at a general `N₀`
    (`skLength_at_baseCase`) for that alphabet.
  - `skBalancedDecompCost := 100` — per-level balanced commutator
    composition cost. Conservative for any alphabet (the SK recursion's
    `V_n · A_F · A_G · A_F⁻¹ · A_G⁻¹` requires 5 sub-word appends; 100
    is a safe upper bound including overhead).
  - `skLengthConst := 1000` — leading constant in the polylog bound,
    derived from the recurrence solution and conservative for
    `skLengthBaseCase = skBalancedDecompCost = 100`.
  - `skLengthExponent := log 5 / log(3/2) ≈ 3.97` — the canonical
    Dawson-Nielsen exponent, alphabet-independent (depends only on the
    super-quadratic recursion rate 3/2 and the 5-fold branching).

The theorem below bounds the value of this recurrence. To turn it into a
bound on words, an alphabet needs a base finder whose words have at most
the starting value of letters. For Clifford+T that hypothesis is false at
100 and true at `N₀ = cliffordTFiniteCover_maxLength`
(`RossSelingerLightweight.lean`).

## Pipeline invariants

- **#10** (no `maxHeartbeats`): respected.
- **#15** (no new axioms): respected.
- **Strengthening discipline**: re-export theorems explicitly stated
  with `GeneratingSet` parametrization for downstream consumers.

-/

import SKEFTHawking.FKLW.GenericSolovayKitaevRecursion

set_option autoImplicit false

namespace SKEFTHawking.FKLW.GenericSU2

open SKEFTHawking.FKLW
open SKEFTHawking.FKLW.SolovayKitaevLengthBound
open SKEFTHawking.FKLW.SolovayKitaevRecursion

/-! ## 1. Documentation: the existing length bound IS the generic length bound

The Phase 6t `skLength_at_skLevel_polylog_le` is already alphabet-agnostic
because `skLength` is defined by a recurrence that does not refer to an
alphabet: 5-fold branching, the starting value `skLengthBaseCase = 100` and
the cost `skBalancedDecompCost` per level. It bounds the words of a compiled
circuit only if the base finder of the alphabet has words of at most 100
letters. For Clifford+T at accuracy `2 ε₀` this is refuted in
`CliffordTBaseLength.lean`. No re-export is needed;
downstream consumers (Wave 6 generic headline, Track instantiations)
call `skLength_at_skLevel_polylog_le` directly.

This module exists as a **DOCUMENTATION ANCHOR** for the Phase 6u Wave 5
deliverable: it codifies the observation that Phase 6t's length bound is
the generic length bound (no rework needed), and serves as the
strengthening-pass discharge target for Wave 6's `skLength` reference. -/

/-- **Wave 5 anchor**: explicit alias of `skLength_at_skLevel_polylog_le`
under the Phase 6u Generic naming, with no superfluous `gs` parameter
(strengthening pass §P5: dummy-parameter elimination).

The Phase 6t bound IS the generic bound; this alias makes the
Wave-5-as-deliverable explicit without adding a dummy argument. -/
theorem skLength_at_skLevel_polylog_le_generic
    (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ ε₀) :
    skLength (skLevel_polylog ε) ≤
      skLengthConst * (Real.log (1 / ε)) ^ skLengthExponent :=
  skLength_at_skLevel_polylog_le ε hε_pos hε_le

end SKEFTHawking.FKLW.GenericSU2
