/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Ported from github.com/mrdouglasny/lgt at commit b8793ccf6a51
(file `LGT/MassGap/DoeblinCondition.lean`). Modified: moved to Lean and Mathlib v4.36.0, placed in a
`SKEFTHawking` namespace, imports consolidated, raised elaboration limits and native evaluation removed where present.
See `docs/references/lattice-gauge-dobrushin/README.md`.

# Doeblin's Condition — imported from markov-semigroups

All Doeblin theory (MarkovKernel, DoeblinCondition, one-step contraction,
exponential mixing, correlation decay) lives in markov-semigroups.
This file re-exports it for use in the LGT mass gap proof.
-/

import Mathlib
import SKEFTHawking.MarkovSemigroups.Convergence.Doeblin

namespace SKEFTHawking.LatticeGauge
open SKEFTHawking.MarkovSemigroups

end SKEFTHawking.LatticeGauge
