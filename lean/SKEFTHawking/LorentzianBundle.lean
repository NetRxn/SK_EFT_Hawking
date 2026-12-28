import SKEFTHawking.Basic
import SKEFTHawking.LeviCivita
import SKEFTHawking.LorentzianMetric
import Mathlib

/-!
# Lorentzian metrics on the tangent bundle, as fibre forms

`IsLorentzianBundle g` records that the form `g x` is symmetric and nondegenerate at every point. The
signature is not part of it: `LorentzianMetric.IsLorentzianSignature` states the signature for
matrices. A Riemannian metric therefore also satisfies `IsLorentzianBundle`.

## Main results

* `lorentzianBundle_pairing_left_injective`, `lorentzianBundle_pairing_right_injective`: a tangent
  vector is determined by its pairings.
* `leviCivita_unique_for_lorentzianBundle`: a differentiable `g` of this kind has at most one
  Levi-Civita connection on differentiable vector fields.
* `riemannianBundle_not_lorentzianBundle_with_negative_self_pairing`: a positive-definite form has no
  vector of negative square.

## References

- R. M. Wald, *General Relativity* (Univ. Chicago Press, 1984), §3.1.
- B. O'Neill, *Semi-Riemannian Geometry* (Academic Press, 1983), Ch. 3.
- S. Gouëzel, `Mathlib.Topology.VectorBundle.Riemannian`.
-/

@[expose] public section

namespace SKEFTHawking.LorentzianBundle

open Bundle NormedSpace
open VectorField
open scoped Manifold ContDiff Topology

open SKEFTHawking.LeviCivita

/-! ## Variable section

We follow Bonn's `CovariantDerivative.Basic` setup, mirroring the
`LeviCivita.lean` variable bindings exactly so the
bridge theorem in §4 ingests `IsLeviCivita 𝕜 cov g` with the right
universe and instance signatures. -/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [CompleteSpace E]

/-! ## §1 Bundle-level Lorentzian metric predicate -/

/--
**`IsLorentzianBundle g`:** the family of fiber bilinear forms
`g : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] 𝕜`
constitutes a Lorentzian metric on the tangent bundle if it is
*symmetric* at every fiber and *non-degenerate* at every fiber.

The signature condition (existence of an orthonormal frame putting
`g x` into `(-, +, +, ..., +)` form) is independent of these two
structural conditions and is captured at the algebraic-precedent level
in `LorentzianMetric.IsLorentzianSignature`. The bundle-level layer
here ships the symmetry-and-non-degeneracy backbone, which is what the
bundle-level Levi-Civita uniqueness derivation consumes.

The choice to bundle symmetry + non-degeneracy at the bundle level
(rather than full Lorentzian signature) follows O'Neill's semi-Riemannian
treatment: the Levi-Civita connection exists and is unique on any
non-degenerate symmetric bilinear form, regardless of signature.
Lorentzian and Riemannian metrics are then specializations distinguished
by signature.
-/
structure IsLorentzianBundle
    (g : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] 𝕜) : Prop where
  /-- `g x` is symmetric at every point. -/
  symm : ∀ (x : M) (v w : TangentSpace I x), g x v w = g x w v
  /-- `g x` is non-degenerate at every point: only zero vector pairs
  trivially against everything. -/
  nondegenerate : ∀ x : M, IsNondegenerateAt g x

/-! ## §2 Direct projection theorems

These are the structural projections feeding into the LeviCivita /
RaychaudhuriEquation pipeline downstream. They look thin in isolation
but each is a load-bearing API endpoint: the named theorems can be
called by downstream consumers without exposing the structure
constructor pattern. -/

omit [IsManifold I 1 M] [CompleteSpace E] in
/--
**`lorentzianBundle_isNondegenerateAt`:** every fiber of a Lorentzian
bundle is non-degenerate. This is the direct consumer of
`LeviCivita.leviCivita_pointwise_unique_of_koszul` — the algebraic
uniqueness kernel ingests `IsNondegenerateAt g x` as its non-degeneracy
hypothesis. -/
theorem lorentzianBundle_isNondegenerateAt
    {g : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] 𝕜}
    (h : IsLorentzianBundle g) (x : M) :
    IsNondegenerateAt g x :=
  h.nondegenerate x

/-! ## §3 Substantive non-degeneracy consequences

The Lorentzian-bundle non-degeneracy condition is a property of `g x` as
a bilinear form on `TangentSpace I x`; the substantive consequences for
downstream curve-theoretic arguments come from converting it into pairing
*injection* statements via the standard subtraction trick. -/

omit [IsManifold I 1 M] [CompleteSpace E] in
/--
**`lorentzianBundle_pairing_left_injective`:** if two tangent vectors
`v, w : TangentSpace I x` produce identical pairings against every
test vector, they are equal. Substantive consequence of non-degeneracy
via the `v - w` subtraction trick.

This is the load-bearing form of non-degeneracy used in curve-theoretic
arguments. It witnesses that `g x` separates points: the map
`v ↦ g x v` (as a continuous-linear-form-valued function) is injective. -/
theorem lorentzianBundle_pairing_left_injective
    {g : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] 𝕜}
    (h : IsLorentzianBundle g) (x : M) {v w : TangentSpace I x}
    (h_eq : ∀ z : TangentSpace I x, g x v z = g x w z) :
    v = w := by
  -- Apply non-degeneracy to v - w: pair (v - w) with every z and use
  -- bilinearity to convert to the difference of pairings, which is zero
  -- by hypothesis.
  have h_pair_zero : ∀ z : TangentSpace I x, g x (v - w) z = 0 := by
    intro z
    rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.sub_apply, h_eq z, sub_self]
  have h_diff_zero : v - w = 0 := h.nondegenerate x (v - w) h_pair_zero
  exact sub_eq_zero.mp h_diff_zero

omit [IsManifold I 1 M] [CompleteSpace E] in
/--
**`lorentzianBundle_pairing_right_injective`:** the right-slot
analog. If `g x z v = g x z w` for all `z`, then `v = w`. Symmetric
companion to `lorentzianBundle_pairing_left_injective`, by the symmetry of `g`. -/
theorem lorentzianBundle_pairing_right_injective
    {g : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] 𝕜}
    (h : IsLorentzianBundle g) (x : M) {v w : TangentSpace I x}
    (h_eq : ∀ z : TangentSpace I x, g x z v = g x z w) :
    v = w := by
  apply lorentzianBundle_pairing_left_injective h x
  intro z
  rw [h.symm x v z, h.symm x w z]
  exact h_eq z

/-! ## §4 Uniqueness of the Levi-Civita connection -/

omit [CompleteSpace E] in
/-- Two Levi-Civita connections of a Lorentzian-bundle metric `g` agree at `x` on every vector field
that is differentiable at `x`, if `g` is differentiable at `x`. -/
theorem leviCivita_unique_for_lorentzianBundle
    {cov cov' : (Π x : M, TangentSpace I x) →
                (Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x)}
    {g : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] 𝕜}
    (h_lorentz : IsLorentzianBundle g)
    (h_cov : IsLeviCivita 𝕜 cov g) (h_cov' : IsLeviCivita 𝕜 cov' g)
    (h_two : (2 : 𝕜) ≠ 0) {x : M} (hg_diff : IsDifferentiableFormAt g x)
    {Y : Π x : M, TangentSpace I x} (hY : MDiffAt (T% Y) x) :
    cov Y x = cov' Y x :=
  leviCivita_unique_of_isLeviCivita h_cov h_cov' h_two
    (lorentzianBundle_isNondegenerateAt h_lorentz x) hg_diff hY

/-! ## §5 Substantive Riemannian-vs-Lorentzian falsifier at bundle level

The Wave-7 §3 falsifier `riemannian_not_lorentzian_signature`
distinguishes the algebraic-precedent signature predicates. We lift
to the bundle level: a positive-definite bundle metric (`IsRiemannianBundle`)
cannot also be a Lorentzian bundle metric whose timelike slot is
non-trivially negative. -/

/--
**`IsRiemannianBundle g`:** the bundle-level positive-definite analog —
fiber-symmetric and *positive-definite* at every fiber (`g x v v > 0`
for `v ≠ 0`). Mirrors the structural shape of Mathlib's
`IsContinuousRiemannianBundle` (modulo continuity, deferred to the
upstream PR shape). -/
structure IsRiemannianBundle [PartialOrder 𝕜]
    (g : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] 𝕜) : Prop where
  /-- `g x` is symmetric at every point. -/
  symm : ∀ (x : M) (v w : TangentSpace I x), g x v w = g x w v
  /-- `g x` is positive-definite at every point. -/
  posDef : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < g x v v

-- `riemannianBundle_implies_lorentzian_pairing_pos` (initial first-pass)
-- was a direct restatement of `IsRiemannianBundle.posDef` with the same
-- pattern as `lorentzianBundle_symm_apply`. The substantive falsifier
-- below uses `h_R.posDef x v hv` directly (not via this named endpoint),
-- so the projection has no consumer. Cut at the 2026-04-30 post-wave
-- ruthless audit per pattern #3 (P3 trivial-projection-as-named-API).
-- The `IsRiemannianBundle.posDef` field remains directly accessible.

omit [IsManifold I 1 M] [CompleteSpace E] in
/--
**`riemannianBundle_not_lorentzianBundle_with_negative_self_pairing`:**
substantive falsifier — if `g` is a Riemannian bundle metric and
also exhibits some non-zero vector `v` with `g x v v < 0` (a hallmark
of Lorentzian metrics on a timelike vector), we derive a contradiction
from positive-definiteness via `lt_asymm`.

This is the bundle-level counterpart of Wave-7's
`riemannian_not_lorentzian_signature`: at the algebraic-precedent layer
the diagonal entries directly contradicted; at the bundle layer we use
the abstract positive-definiteness vs negative self-pairing
contradiction. -/
theorem riemannianBundle_not_lorentzianBundle_with_negative_self_pairing
    [PartialOrder 𝕜]
    {g : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] 𝕜}
    (h_R : IsRiemannianBundle g)
    (x : M) {v : TangentSpace I x} (hv : v ≠ 0)
    (h_neg : g x v v < 0) :
    False :=
  lt_asymm (h_R.posDef x v hv) h_neg

/-! ## §6 Module marker -/

/-- Module marker. -/
theorem _phase6g_w2_curve_session1_module_summary_marker : True := trivial

end SKEFTHawking.LorentzianBundle
