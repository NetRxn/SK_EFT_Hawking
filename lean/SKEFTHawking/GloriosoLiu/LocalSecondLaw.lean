/-
# The sign of the imaginary part under the axioms, and where the local second law is

A local second law says that a current `S^μ` exists with `∂_μ S^μ ≥ 0` on every solution of the
equation of motion. This module does not contain such a statement. It records the fact that the
axioms `SKEFTAxioms` contain directly: the imaginary part of the Lagrangian is not negative for any
values of the fields.

The local second law of the damped phonon, with an explicit current, derivatives of this current and
the equation of motion, is `phonon_local_second_law` in `GloriosoLiu/PhononEntropyCurrent.lean`.
There the divergence of the current equals the imaginary part of the Lagrangian at the one field
`ψ_a = β ∂_t ψ_r`, on solutions; it is not the imaginary part at every `ψ_a`.

References:
- Glorioso-Liu, arXiv:1612.07705, for the general theorem, which is not proved in this library
- Glorioso-Crossley-Liu, arXiv:1701.07817
- Liu-Glorioso, lectures, arXiv:1805.09331
-/
import SKEFTHawking.GloriosoLiu.Axioms
import SKEFTHawking.GloriosoLiu.EntropyCurrent
import SKEFTHawking.SKDoubling
import Mathlib.Tactic.Basic

namespace SKEFTHawking.GloriosoLiu

open SKEFTHawking.SKDoubling

/-- **The imaginary part of the Lagrangian is not negative under the axioms.** This is the axiom
`SKEFTAxioms.reflection_pos`, written out for given values of the fields. It contains no current, no
derivative of a current and no equation of motion, so it is not a second law. -/
theorem lagrangian_im_nonneg_of_SKEFTAxioms {action : SKAction} {β : ℝ}
    (A : SKEFTAxioms action β) (f : SKFields) : 0 ≤ (action.lagrangian f).2 :=
  A.reflection_pos f

end SKEFTHawking.GloriosoLiu
