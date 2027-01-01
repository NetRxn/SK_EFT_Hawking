/-
The sign of two crossing loops and the mutual phase of the toric code anyons.

`ToricLogicalQubits` derives the sign of two crossing loop operators on the lattice.
`ToricCodeCenter` defines a table of exchange phases for four anyon labels. This file states that
the sign on the lattice and the product of the two exchange phases of the electric and the magnetic
label are the same number. It compares two values. It does not derive a braiding from the lattice,
and it does not identify the lattice excitations with the labels.

The product is used, and not one of the two phases, because only the product does not depend on
the choice of basis (gauge) in the exchange phases.
-/

import SKEFTHawking.FaultTolerance.ToricLogicalQubits
import SKEFTHawking.ToricCodeCenter

namespace SKEFTHawking.FaultTolerance.ToricCode

/-- **The same sign.** The `Z` operator of a straight loop and the `X` operator of a straight dual
loop that crosses it commute up to a sign, and this sign equals the product `R(e,m) R(m,e)` of the
table `braidingPhase`. This compares two values; no braiding is derived. -/
theorem pauliXZ_crossing_eq_mutual_phase {L : ℕ} [NeZero L] (b : Bool) (t t' : ZMod L) :
    pauliXZ (0, primalLoop b t) * pauliXZ (dualLoop b t', 0) =
      ((braidingPhase .electric .magnetic * braidingPhase .magnetic .electric : ℤ) : ℂ) •
        (pauliXZ (dualLoop b t', 0) * pauliXZ (0, primalLoop b t)) := by
  have h := pauliXZ_primalLoop_mul_dualLoop b b t t'
  rw [ite_eq_left rfl] at h
  rw [mutual_statistics_em, Int.cast_neg, Int.cast_one]
  exact h

end SKEFTHawking.FaultTolerance.ToricCode
