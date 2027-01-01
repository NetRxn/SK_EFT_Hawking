import SKEFTHawking.Basic
import SKEFTHawking.CausalStructure
import SKEFTHawking.ADMFormalism
import Mathlib

/-!
# Names for the Cauchy problem of the Einstein equations (Phase 6g Wave 5)

The Einstein vacuum equations have a well-posed initial value problem in harmonic coordinates
(Fourès-Bruhat 1952), and initial data that satisfy the constraints have a unique maximal globally
hyperbolic development (Choquet-Bruhat and Geroch 1969). **Neither theorem is proved or stated in
this library.** This module only reserves names:

* `IsHarmonicGauge` and `IsBelRobinsonEnergyFinite` are placeholders. Both hold for every argument
  and must not be used as evidence for anything.
* `IsGloballyHyperbolicDevelopment S` is a second name for `S.IsGloballyHyperbolic`.

There is no predicate for the well-posedness of the Einstein equations here. A well-posed field
equation with proofs of existence, uniqueness, continuous dependence and finite propagation speed is
the one-dimensional wave equation, see `WaveCauchyProblem.WaveProblemWellPosed` and
`WaveCauchyProblem.waveProblemWellPosed_iff` in `WaveCauchyProblem.lean`. That result says nothing
about the Einstein equations.

## References

- Y. Fourès-Bruhat, *Acta Math.* **88**, 141 (1952).
- Y. Choquet-Bruhat, R. Geroch, *Commun. Math. Phys.* **14**, 329 (1969).
- Y. Choquet-Bruhat, *General Relativity and the Einstein Equations* (2009).
- D. Christodoulou, *Mathematical Problems of General Relativity I* (2008).
-/

@[expose] public section

namespace SKEFTHawking.CauchyProblem

open SKEFTHawking.CausalStructure

/-! ## §1 Placeholders -/

/-- **Placeholder, true for every spacetime and every chart.** The intended condition is the wave
equation `□_g x^μ = 0` for the coordinate functions. The body only says that some number is zero and
that `x p μ = x p μ`. -/
def IsHarmonicGauge (S : Spacetime) (x : S.Event → Fin 4 → ℝ) : Prop :=
  ∀ p : S.Event, ∀ μ : Fin 4, ∃ box_x_μ : ℝ, box_x_μ = 0
  ∧ x p μ = x p μ  -- placeholder for actual `□_g x^μ = 0` content

/-- **Placeholder, defined to be `True`.** The intended condition is that the Bel-Robinson energy on
the given surface is finite. -/
def IsBelRobinsonEnergyFinite (_S : Spacetime) (_Sigma : Set _S.Event) : Prop :=
  True

/-! ## §2 Globally hyperbolic developments -/

/-- A second name for `S.IsGloballyHyperbolic`. Initial data, maximality and uniqueness up to
isometry are not part of the definition. -/
def IsGloballyHyperbolicDevelopment (S : Spacetime) : Prop :=
  S.IsGloballyHyperbolic

/-- The two names `IsGloballyHyperbolic` and `IsGloballyHyperbolicDevelopment` agree, by definition.
The existence of a development of given initial data is not addressed. -/
theorem isGloballyHyperbolic_implies_isGloballyHyperbolicDevelopment
    (S : Spacetime) (h_GH : S.IsGloballyHyperbolic) :
    IsGloballyHyperbolicDevelopment S :=
  h_GH

/-- The previous statement for the real-line spacetime. Its global hyperbolicity is a
hypothesis. -/
theorem realLineSpacetime_isGloballyHyperbolicDevelopment_under_GH
    (h_GH : Spacetime.realLineSpacetime.IsGloballyHyperbolic) :
    IsGloballyHyperbolicDevelopment Spacetime.realLineSpacetime :=
  isGloballyHyperbolic_implies_isGloballyHyperbolicDevelopment _ h_GH

/-- Module marker without content. -/
theorem _phase6g_w5_module_summary_marker : True := trivial

end SKEFTHawking.CauchyProblem
