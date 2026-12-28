import SKEFTHawking.Basic
import SKEFTHawking.BundleRiemann
import Mathlib

/-!
# Uniqueness of the Levi-Civita connection for a nondegenerate symmetric form

Two torsion-free connections that preserve the same nondegenerate symmetric form `g` on the tangent
bundle agree on every vector field that is differentiable at the point. The proof is the Koszul
argument. It needs `2 ≠ 0` in the field and no positivity, so Lorentzian metrics are covered.

## Main results

* `IsLeviCivita cov g`: `cov` is a covariant derivative, torsion-free on differentiable fields, and
  preserves the symmetric form `g`.
* `koszul_identity_of_isLeviCivita`: the Koszul formula for `2 · g(∇_X Y, Z)`.
* `leviCivita_unique_of_isLeviCivita`: uniqueness. The hypotheses are nondegeneracy and
  differentiability of `g` at the point, and differentiability of the one field that is
  differentiated.
* `exists_not_mdifferentiableAt`: at a point that is not isolated some vector field is not
  differentiable. A hypothesis that asks all vector fields to be differentiable there cannot hold.
* `flatConnection_isLeviCivita`, `isDifferentiableFormAt_const`: the hypotheses hold for every
  constant symmetric form on a vector space, whatever its signature.

## Relation to Mathlib

`Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita` proves existence and
uniqueness for finite-dimensional real Riemannian manifolds. This module has no existence theorem
for a general `g`. It covers forms that are not positive definite, other fields, and infinite
dimension.

## References

- R. M. Wald, *General Relativity* (Univ. Chicago Press, 1984), Theorem 3.1.1.
- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry* Vol. I (Wiley, 1963),
  Theorem IV.2.2.
- P. Massot, M. Rothgang, H. Macbeth, covariant derivatives and torsion in Mathlib.
-/

@[expose] public section

namespace SKEFTHawking.LeviCivita

open Bundle NormedSpace
open VectorField
open scoped Manifold ContDiff Topology

/-! ## Variable section

We follow Bonn's `CovariantDerivative.Basic` setup, restricted to the
tangent bundle (V := TangentSpace I) since Levi-Civita is a structure
on the tangent connection specifically. -/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [CompleteSpace E]

/-! ## §1 Non-degeneracy hypothesis

We state non-degeneracy of `g` at a point as a pointwise predicate on
the bilinear form. -/

/-- `g x` is non-degenerate at `x` if its only "null vector" is zero:
for any `v : TangentSpace I x`, if `g x v w = 0` for all `w`, then
`v = 0`. -/
def IsNondegenerateAt
    (g : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] 𝕜) (x : M) : Prop :=
  ∀ v : TangentSpace I x, (∀ w : TangentSpace I x, g x v w = 0) → v = 0

/-! ## §2 Pointwise uniqueness from Koszul identity (substantive kernel)

The substantive uniqueness step: if two connections `cov`, `cov'` both
satisfy the same Koszul-bilinear-form identity at a point (i.e.,
`g x (cov Y x (X x)) (Z x) = g x (cov' Y x (X x)) (Z x)` for all `X, Y, Z`
at `x`), and `g x` is non-degenerate, then `cov Y x (X x) = cov' Y x (X x)`
for all `X, Y` (i.e., the connections agree pointwise on values of
sections at `x`).

This is the algebraic kernel of the Levi-Civita uniqueness argument —
the bilinearity-of-`g` step that converts a Koszul identity (RHS depending
only on `g, X, Y, Z` and not on `cov`) into pointwise equality of
connections. -/

omit [CompleteSpace E] in
/-- Pointwise uniqueness from Koszul identity: if both connections satisfy
the same `g`-paired identity at `x` for all test sections `X, Y, Z`, and
`g x` is non-degenerate, then they agree pointwise on section values. -/
theorem leviCivita_pointwise_unique_of_koszul
    {cov cov' : (Π x : M, TangentSpace I x) →
                (Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x)}
    {g : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] 𝕜}
    (x : M)
    (hg_nondeg : IsNondegenerateAt g x)
    (h_koszul : ∀ (X Y Z : Π x : M, TangentSpace I x),
                  g x (cov Y x (X x)) (Z x) = g x (cov' Y x (X x)) (Z x)) :
    ∀ (X Y : Π x : M, TangentSpace I x), cov Y x (X x) = cov' Y x (X x) := by
  intro X Y
  -- The difference v := cov Y x (X x) - cov' Y x (X x) is a tangent vector
  -- at x. We show it pairs to zero with every w via h_koszul, then apply
  -- non-degeneracy.
  set v := cov Y x (X x) - cov' Y x (X x)
  -- For any vector w : TangentSpace I x, we'd like to use h_koszul with
  -- some Z such that Z x = w. The simplest choice: Z is any section with
  -- Z x = w (the section argument is universal in h_koszul, so we can
  -- substitute any section whose value at x is w).
  -- Apply non-degeneracy: ∀ w, g x v w = 0 ⟹ v = 0
  have h_eq : v = 0 := by
    apply hg_nondeg
    intro w
    -- Choose Z := fun y => extend (TangentSpace I x) w applied at y, or
    -- any section with Z x = w. The key is that h_koszul holds for all
    -- sections including ones with specific values at x.
    -- Use the constant-extension: Z := fun _ => w (this isn't well-typed
    -- since w : TangentSpace I x and we need Z y : TangentSpace I y for
    -- y : M; in general, sections must vary their type with y.) Use
    -- the bundle's `extend` machinery instead — `extend (TangentSpace I) w`
    -- gives a section Z with Z x = w.
    --
    have hZ : ∃ Z : Π y : M, TangentSpace I y, Z x = w :=
      ⟨FiberBundle.extend E w, by simp⟩
    obtain ⟨Z, hZx⟩ := hZ
    -- Now apply h_koszul to (X, Y, Z) and rewrite using hZx and v = ...
    have h := h_koszul X Y Z
    -- h : g x (cov Y x (X x)) (Z x) = g x (cov' Y x (X x)) (Z x)
    rw [hZx] at h
    -- h : g x (cov Y x (X x)) w = g x (cov' Y x (X x)) w
    -- Goal: g x v w = 0; v = cov Y x (X x) - cov' Y x (X x)
    show g x v w = 0
    simp only [v, ContinuousLinearMap.map_sub, ContinuousLinearMap.sub_apply, h, sub_self]
  -- v = 0 ⟹ cov Y x (X x) = cov' Y x (X x)
  have : cov Y x (X x) = cov' Y x (X x) := by
    have := h_eq
    simp only [v, sub_eq_zero] at this
    exact this
  exact this

/-! ## §3 The predicate `IsLeviCivita`

The torsion and metric conditions are asked only for fields that are differentiable at the point, as
in the textbook definition. -/

variable (𝕜) in
/-- A connection `cov` on the tangent bundle is **Levi-Civita** with
respect to a bilinear form `g` if it is a covariant derivative
(`IsCovariantDerivativeOn`), torsion-free, the bilinear form is
symmetric, and the connection is metric-compatible (annihilates `g`). -/
structure IsLeviCivita
    (cov : (Π x : M, TangentSpace I x) →
            (Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x))
    (g : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] 𝕜) : Prop where
  /-- `cov` is a covariant derivative on the tangent bundle (Bonn's
  `IsCovariantDerivativeOn`). -/
  is_cov : IsCovariantDerivativeOn E cov Set.univ
  /-- Torsion-free on fields differentiable at the point:
  `cov W x (V x) - cov V x (W x) = mlieBracket I V W x`. -/
  torsion_free : ∀ (V W : Π x : M, TangentSpace I x) (x : M),
                  MDiffAt (T% V) x → MDiffAt (T% W) x →
                  cov W x (V x) - cov V x (W x) = mlieBracket I V W x
  /-- Symmetry of the bilinear form: `g x u v = g x v u` at every point
  and on every pair of tangent vectors. -/
  metric_symm : ∀ (x : M) (u v : TangentSpace I x), g x u v = g x v u
  /-- Metric-compatible: the connection annihilates `g`. Stated as the
  bilinear directional-derivative identity using Mathlib's
  `extDerivFun` (clean 𝕜-valued exterior derivative of a
  scalar function on `M`). Smoothness hypotheses are surfaced inline so
  the predicate is independent of the choice of smoothness scaffolding. -/
  metric_compatible : ∀ (X Y Z : Π x : M, TangentSpace I x) (x : M),
                       MDiffAt (T% Y) x → MDiffAt (T% Z) x →
                       MDiffAt (fun y => g y (Y y) (Z y)) x →
                       extDerivFun I (fun y => g y (Y y) (Z y)) x (X x) =
                         g x (cov Y x (X x)) (Z x) + g x (Y x) (cov Z x (X x))

/-! ## §4 Koszul identity from `IsLeviCivita`

Metric compatibility at the three cyclic shifts of `(X, Y, Z)`, the symmetry of `g` and the torsion
condition give `2 · g(∇_X Y, Z)` in terms of `g`, `X`, `Y`, `Z` alone. -/

omit [CompleteSpace E] in
/-- **Koszul identity for Levi-Civita connections.** From `IsLeviCivita
cov g`, the connection's `g`-pairing satisfies the Koszul bilinear-form
identity. The RHS depends only on `g`, `X`, `Y`, `Z`, so two
`IsLeviCivita` connections must produce equal `g`-pairings (uniqueness). -/
theorem koszul_identity_of_isLeviCivita
    {cov : (Π x : M, TangentSpace I x) →
            (Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x)}
    {g : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] 𝕜}
    (h : IsLeviCivita 𝕜 cov g)
    (X Y Z : Π x : M, TangentSpace I x) (x : M)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (h_g_YZ : MDiffAt (fun y => g y (Y y) (Z y)) x)
    (h_g_ZX : MDiffAt (fun y => g y (Z y) (X y)) x)
    (h_g_XY : MDiffAt (fun y => g y (X y) (Y y)) x) :
    (2 : 𝕜) * g x (cov Y x (X x)) (Z x) =
      extDerivFun I (fun y => g y (Y y) (Z y)) x (X x) +
        extDerivFun I (fun y => g y (Z y) (X y)) x (Y x) -
        extDerivFun I (fun y => g y (X y) (Y y)) x (Z x) +
        g x (mlieBracket I X Y x) (Z x) -
        g x (mlieBracket I X Z x) (Y x) -
        g x (mlieBracket I Y Z x) (X x) := by
  -- Apply metric-compat at three cyclic shifts:
  -- (I): mfderiv g(Y,Z) x (X x) = g(∇_X Y, Z) + g(Y, ∇_X Z)
  have hI := h.metric_compatible X Y Z x hY hZ h_g_YZ
  -- (II): mfderiv g(Z,X) x (Y x) = g(∇_Y Z, X) + g(Z, ∇_Y X)
  have hII := h.metric_compatible Y Z X x hZ hX h_g_ZX
  -- (III): mfderiv g(X,Y) x (Z x) = g(∇_Z X, Y) + g(X, ∇_Z Y)
  have hIII := h.metric_compatible Z X Y x hX hY h_g_XY
  -- Symmetry of g at point x — only the three slot-2-to-slot-1 swaps used
  -- by the (I), (II), (III) substitutions:
  --   g(Y, ∇_X Z) ↔ g(∇_X Z, Y), g(Z, ∇_Y X) ↔ g(∇_Y X, Z), g(X, ∇_Z Y) ↔ g(∇_Z Y, X).
  have symm_YXZ : g x (Y x) (cov Z x (X x)) = g x (cov Z x (X x)) (Y x) :=
    h.metric_symm x (Y x) (cov Z x (X x))
  have symm_ZYX : g x (Z x) (cov X x (Y x)) = g x (cov X x (Y x)) (Z x) :=
    h.metric_symm x (Z x) (cov X x (Y x))
  have symm_XZY : g x (X x) (cov Y x (Z x)) = g x (cov Y x (Z x)) (X x) :=
    h.metric_symm x (X x) (cov Y x (Z x))
  -- Torsion-free at three pairs:
  -- TF(X,Z): cov Z x (X x) - cov X x (Z x) = mlieBracket I X Z x
  have hTF_XZ := h.torsion_free X Z x hX hZ
  -- TF(Y,Z): cov Z x (Y x) - cov Y x (Z x) = mlieBracket I Y Z x
  have hTF_YZ := h.torsion_free Y Z x hY hZ
  -- TF(X,Y): cov Y x (X x) - cov X x (Y x) = mlieBracket I X Y x
  have hTF_XY := h.torsion_free X Y x hX hY
  -- The proof: substitute hI, hII, hIII into LHS, use symmetry to align,
  -- apply TF at cross-pairs, simplify. Use linear_combination over 𝕜.
  --
  -- After symmetry rewrites in the 6 RHS cov-terms and TF substitutions,
  -- the algebra reduces to:
  --   (I) + (II) - (III) = 2 g(cov Y x (X x), Z x) + bracket terms
  -- which matches the target identity.
  --
  -- The bilinearity of `g x` (continuous linear in both slots) gives the
  -- `g x (a - b) c = g x a c - g x b c` etc. needed for linear_combination.
  -- We use ContinuousLinearMap.map_sub on `g x` and on `(g x v)` to push
  -- subtractions through.
  have bilin_left_XZ : g x (cov Z x (X x) - cov X x (Z x)) (Y x)
      = g x (cov Z x (X x)) (Y x) - g x (cov X x (Z x)) (Y x) := by
    rw [(g x).map_sub]; rfl
  have bilin_left_YZ : g x (cov Z x (Y x) - cov Y x (Z x)) (X x)
      = g x (cov Z x (Y x)) (X x) - g x (cov Y x (Z x)) (X x) := by
    rw [(g x).map_sub]; rfl
  have bilin_left_XY : g x (cov Y x (X x) - cov X x (Y x)) (Z x)
      = g x (cov Y x (X x)) (Z x) - g x (cov X x (Y x)) (Z x) := by
    rw [(g x).map_sub]; rfl
  -- Translate TF into bilinear-pair form:
  have hg_TF_XZ : g x (cov Z x (X x)) (Y x) - g x (cov X x (Z x)) (Y x)
                = g x (mlieBracket I X Z x) (Y x) := by
    rw [← bilin_left_XZ, hTF_XZ]
  have hg_TF_YZ : g x (cov Z x (Y x)) (X x) - g x (cov Y x (Z x)) (X x)
                = g x (mlieBracket I Y Z x) (X x) := by
    rw [← bilin_left_YZ, hTF_YZ]
  have hg_TF_XY : g x (cov Y x (X x)) (Z x) - g x (cov X x (Y x)) (Z x)
                = g x (mlieBracket I X Y x) (Z x) := by
    rw [← bilin_left_XY, hTF_XY]
  -- Combine via linear_combination. The final identity is a linear
  -- combination of hI, hII, hIII, hg_TF_XZ, hg_TF_YZ, hg_TF_XY plus
  -- six metric-symmetry rewrites.
  linear_combination
    -hI - hII + hIII - symm_YXZ - symm_ZYX + symm_XZY
      - hg_TF_XZ - hg_TF_YZ + hg_TF_XY

/-! ## §5 Uniqueness -/

omit [CompleteSpace E]

/-- The bilinear form `g` is differentiable at `x`: it pairs vector fields differentiable at `x` to
functions differentiable at `x`. -/
def IsDifferentiableFormAt
    (g : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] 𝕜) (x : M) : Prop :=
  ∀ Y Z : Π x : M, TangentSpace I x, MDiffAt (T% Y) x → MDiffAt (T% Z) x →
    MDiffAt (fun y => g y (Y y) (Z y)) x

/-- **Uniqueness of the Levi-Civita connection.** Two Levi-Civita connections of the same form `g`
agree at `x` on every vector field that is differentiable at `x`, if `g` is nondegenerate and
differentiable at `x` and `2 ≠ 0`. A connection is not constrained on fields that are not
differentiable, so the hypothesis on `Y` is needed. -/
theorem leviCivita_unique_of_isLeviCivita {cov cov' : (Π x : M, TangentSpace I x) →
                (Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x)}
    {g : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] 𝕜}
    (h : IsLeviCivita 𝕜 cov g) (h' : IsLeviCivita 𝕜 cov' g)
    (h_two : (2 : 𝕜) ≠ 0) {x : M} (hg_nondeg : IsNondegenerateAt g x)
    (hg_diff : IsDifferentiableFormAt g x)
    {Y : Π x : M, TangentSpace I x} (hY : MDiffAt (T% Y) x) :
    cov Y x = cov' Y x := by
  ext v
  rw [← sub_eq_zero]
  refine hg_nondeg _ fun w => ?_
  have hX := FiberBundle.mdifferentiableAt_extend I E v
  have hZ := FiberBundle.mdifferentiableAt_extend I E w
  have k := koszul_identity_of_isLeviCivita h _ Y _ x hX hY hZ
    (hg_diff _ _ hY hZ) (hg_diff _ _ hZ hX) (hg_diff _ _ hX hY)
  have k' := koszul_identity_of_isLeviCivita h' _ Y _ x hX hY hZ
    (hg_diff _ _ hY hZ) (hg_diff _ _ hZ hX) (hg_diff _ _ hX hY)
  have e := mul_left_cancel₀ h_two (k.trans k'.symm)
  simp only [FiberBundle.extend_apply_self] at e
  rw [map_sub, sub_apply, e, sub_self]

/-- Some vector field is not differentiable at a point that is not isolated, in positive dimension.
Uniqueness therefore cannot be stated with a hypothesis that all vector fields are differentiable at
the point. -/
theorem exists_not_mdifferentiableAt [Nontrivial E] (x : M) [(𝓝[≠] x).NeBot] :
    ∃ X : Π x : M, TangentSpace I x, ¬ MDiffAt (T% X) x := by
  classical
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  let W : Π y : M, TangentSpace I y := fun y => if y = x then (w : E) else (0 : E)
  refine ⟨W, fun h => ?_⟩
  have hc : ContinuousAt (fun y => (trivializationAt E (TangentSpace I) x ⟨y, W y⟩).2) x :=
    ((mdifferentiableAt_section I W).1 h).continuousAt
  have hb : (trivializationAt E (TangentSpace I : M → Type _) x).baseSet ∈ 𝓝 x :=
    (trivializationAt E (TangentSpace I : M → Type _) x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' x)
  have h0 : (fun y => (trivializationAt E (TangentSpace I) x ⟨y, W y⟩).2) =ᶠ[𝓝[≠] x]
      fun _ => (0 : E) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hb, self_mem_nhdsWithin] with y hy hne
    have : W y = 0 := ite_eq_right hne
    rw [this]
    exact ((trivializationAt E (TangentSpace I : M → Type _) x).linear 𝕜 hy).map_zero
  have hz := tendsto_nhds_unique ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' h0)
    tendsto_const_nhds
  have hx : W x = w := ite_eq_left rfl
  rw [hx] at hz
  apply hw
  have hmem := FiberBundle.mem_baseSet_trivializationAt' (F := E)
    (E := (TangentSpace I : M → Type _)) x
  have hinj := ((trivializationAt E (TangentSpace I : M → Type _) x).continuousLinearEquivAt 𝕜 x
    hmem).injective
  exact hinj (hz.trans (map_zero _).symm)

/-! ## §6 The hypotheses hold for flat space of any signature -/

section Flat

variable (𝕜 E) in
/-- The flat connection of a vector space: the derivative of the components. -/
noncomputable def flatConnection (σ : Π x : E, TangentSpace 𝓘(𝕜, E) x) (x : E) :
    TangentSpace 𝓘(𝕜, E) x →L[𝕜] TangentSpace 𝓘(𝕜, E) x :=
  fderiv 𝕜 (fun y => (σ y : E)) x

/-- A vector field on a vector space that is differentiable as a section has differentiable
components. -/
lemma differentiableAt_of_mdifferentiableAt_section {σ : Π x : E, TangentSpace 𝓘(𝕜, E) x} {x : E} (h : MDiffAt (T% σ) x) :
    DifferentiableAt 𝕜 (fun y => (σ y : E)) x := by
  rw [mdifferentiableAt_section] at h
  have h' : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E) (fun y => (σ y : E)) x := by simpa using h
  exact h'.differentiableAt

/-- The flat connection is a Levi-Civita connection of every constant symmetric form, degenerate or
not and of any signature. -/
theorem flatConnection_isLeviCivita (b : E →L[𝕜] E →L[𝕜] 𝕜) (hb : ∀ u v, b u v = b v u) :
    IsLeviCivita 𝕜 (flatConnection 𝕜 E) (fun _ => b) where
  is_cov := by
    constructor
    · intro σ σ' x hσ hσ' _
      exact fderiv_fun_add (𝕜 := 𝕜) (E := E) (F := E) (differentiableAt_of_mdifferentiableAt_section hσ) (differentiableAt_of_mdifferentiableAt_section hσ')
    · intro σ g x hσ hg _
      rw [mvfderiv_eq_fderiv]
      exact fderiv_fun_smul (𝕜 := 𝕜) (E := E) (F := E) hg.differentiableAt (differentiableAt_of_mdifferentiableAt_section hσ)
  torsion_free V W x _ _ := by
    have h : mlieBracket 𝓘(𝕜, E) V W = lieBracket 𝕜 (E := E) V W := by
      rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
      exact lieBracketWithin_univ (𝕜 := 𝕜) (E := E)
    exact (congrFun h x).symm
  metric_symm _ := hb
  metric_compatible X Y Z x hY hZ _ := by
    have h := b.isBoundedBilinearMap.hasFDerivAt ((Y x : E), (Z x : E))
    have := (h.comp x ((differentiableAt_of_mdifferentiableAt_section hY).hasFDerivAt.prodMk (differentiableAt_of_mdifferentiableAt_section hZ).hasFDerivAt)).fderiv
    change mvfderiv 𝓘(𝕜, E) (fun y => b (Y y) (Z y)) x (X x) = _
    rw [mvfderiv_eq_fderiv]
    refine (congrArg (fun L : E →L[𝕜] 𝕜 => L (X x)) this).trans ?_
    exact add_comm _ _

/-- A constant form on a vector space is differentiable at every point. -/
theorem isDifferentiableFormAt_const (b : E →L[𝕜] E →L[𝕜] 𝕜) (x : E) :
    IsDifferentiableFormAt (I := 𝓘(𝕜, E)) (fun _ => b) x := fun Y Z hY hZ => by
  have h := b.isBoundedBilinearMap.hasFDerivAt ((Y x : E), (Z x : E))
  exact (h.comp x ((differentiableAt_of_mdifferentiableAt_section hY).hasFDerivAt.prodMk
    (differentiableAt_of_mdifferentiableAt_section hZ).hasFDerivAt)).differentiableAt.mdifferentiableAt

end Flat

/-- Module marker. -/
theorem _phase6f_w8_session5_module_summary_marker : True := trivial

end SKEFTHawking.LeviCivita

end
