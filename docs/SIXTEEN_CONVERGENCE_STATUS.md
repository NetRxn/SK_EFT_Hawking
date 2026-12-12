# The "16 Convergence" — proved / hypothesis / enumerated / refuted

**Canonical framing doc (created 2026-06-13).** Purpose: a single quotable source separating what the project
has *proved* about the recurring number 16 from what it *carries as a hypothesis*, what it merely *enumerates*,
and what it has *proved is not true*. Companion to `RokhlinBridge.lean` (whose own docstring already enforces
"enumeration, not unification") and `RokhlinArfNoGo.lean` (the machine-checked lattice-Arf no-go). The
formalization plan for a *genuine* common-origin proof is `docs/roadmaps/Phase5qE_SixteenConvergence_Roadmap.md`.

> **One-line rule for all papers/talks:** the load-bearing physics result is **three generations**, and it does
> **not** depend on the "16 convergence." Describe the convergence as a **formal enumeration** connected in the
> literature by spin-bordism — never as a "formally verified unification." (`RokhlinBridge.lean:108`.)

---

## 1. The load-bearing result (does NOT use the convergence)

Three generations follows from a short, self-standing chain — exactly one "16" enters, via the fermion count:

1. **SM fermion content** ⟹ `c₋ = 8` per generation (16 Weyl/generation × ½ = 8), hence `8·N_f` additively. — `fermion_count_gives_central_charge` (WangBridge: `weyl_central_charge (∑ components) = 8`), kernel-pure.
2. **Modular invariance** of the Dedekind-η framing anomaly ⟹ `24 ∣ c₋`. — physics premise (consistency requirement).
3. Arithmetic: `24 ∣ 8·N_f ⟺ 3 ∣ N_f`. — `generation_constraint_iff` (proved via two divisibility helper lemmas).

Rokhlin's 16, the ℤ₁₆ anomaly, and Kitaev's 16 appear **nowhere** in this proof (verified: `generation_constraint_iff`'s
import closure never touches the Rokhlin / lattice / Arf machinery; blast radius of the whole Rokhlin leg = narrative-only).

## 2. What `sixteen_convergence_full` literally is — an ENUMERATION

Unfolded, the theorem is the conjunction: `(SM count = 16) ∧ (16 ≡ 0 mod 16, a tautology) ∧ (the Rokhlin
hypothesis you fed in) ∧ (SM count = 16 again, retyped)`. Its own docstring (`RokhlinBridge.lean:100`):

> *"The theorem records, in the proof assistant, that the numeral '16' appears in these four contexts. It does
> NOT demonstrate a common origin… Papers citing this theorem MUST describe it as a formal enumeration, not a
> formal unification… never 'formally verified convergence'."*

## 3. The four 16s — by status

| Facet | What the 16 actually is | Status |
|---|---|---|
| **SM Weyl count = 16** | the **16 of Spin(10)** (irreducible real spinor; 10⊕5̄⊕1, the 1 = ν_R) | ✅ **proved** (`total_components_with_nu_R`); the only 16 that feeds the physics. **Branching realized** (Phase 5q.E W2, `Spin10Sixteen.lean`): the SU(5) decomposition `16 → 10 ⊕ 5̄ ⊕ 1` is machine-checked at the dimension/assignment level — multiplets are even exterior powers Λ⁰,Λ²,Λ⁴ (`C(5,0)+C(5,2)+C(5,4)=2⁴`), Georgi–Glashow assignment is a verified partition, and **hypercharge is traceless over each multiplet and the full 16** (`hypercharge_traceless_*`, the GUT charge-quantization consistency). (Constructing the spinor *module* is still Mathlib-absent.) |
| **ℤ₁₆ global anomaly** | SM Dai–Freed anomaly for the spin/ℤ₄ structure is ℤ₁₆-valued; 16 fermions cancel it (GEM 2018) | ⚠️ **cited input** — bordism `= ℤ₁₆` not formalized; the arithmetic consequence (16-fermion cancellation with ν_R) IS proved (`z16_anomaly_always_cancels_with_nu_R`, `z16_anomaly_without_nu_R`) |
| **Rokhlin `16∣σ`** | Ω₄^Spin ≅ ℤ (K3, σ=−16); Dirac index even | ⚠️ **8∣σ proved** (van der Blij) **+ tracked hypothesis** `topo : 2∣σ/8` (geometric Â-genus/Guillou–Marin factor) |
| **Kitaev 16-fold way** | 16 (2+1)D topological-SC phases by chiral central charge mod 16 | ✅ **central-charge ℤ₁₆ formalized as a faithful character** (Phase 5q.E W1, `KitaevSixteenFold.lean`): `c₋(ν)=ν/2`, the 16 charges pairwise-distinct mod 8 (`kitaevCentralCharge_faithful` — *the* 16-fold statement), bosonic index-8 sub-sector, SM lands on the trivial class. (The *categorical* 16-fold-way / super-modular ℤ₁₆-torsor structure is still cited, not formalized.) |

## 3.5 The explicit-maps upgrade (Phase 5q.E, 2026-06-13) — enumeration with explicit maps

Phase 5q.E replaces the bare enumeration (`sixteen_convergence_full`, whose one conjunct is the
tautology `(16:ZMod 16)=0`) with **explicit faithful maps** for the buildable facets, and proves
the convergence **constrains, it does not derive** — the rigorous answer to "is 'all the same 16'
just coincidence-spotting?":

- **Faithful Kitaev character** (`KitaevSixteenFold.lean`): the 16 phases carry 16 *genuinely
  distinct* central charges mod 8 (`kitaevCentralCharge_faithful`). So the shared ℤ₁₆ has 16
  physically-distinct realizations.
- **SM is one of sixteen** (`SixteenConvergenceExplicit.sm_trivial_among_sixteen_distinct`): the SM
  realizes the *trivial* element (class 0), but `ν=1` is provably a different phase — so the ℤ₁₆
  **does not single out the SM**. It constrains; it does not derive.
- **Explicit facet-1 → facet-4 composition** (`sm_count_trivializes_z16`): the Spin(10) branching
  sum `dim(10)+dim(5̄)+dim(1)=16` is *the* integer whose Kitaev class is `0` — a genuine
  composition of explicit maps, not a numerical coincidence of two 16s.
- **The anomaly-phase character μ₁₆** (`AnomalyPhaseCharacter.lean`): the explicit finite map
  `e^{2πiν/16} ∈ μ₁₆` realizing the shared ℤ₁₆ as 16th roots of unity, with the genuine
  central-charge → phase relation `anomalyPhase ν = e^{2πi·c₋(ν)/8}` (Vafa form, label level).
  The concrete Ising calculation uses the squared dimensions and twists in `QCyc16`.
  Kernel reduction gives `D² = 4` and `p₊ = 2ζ₁₆`. Evaluating the reduced coefficients at
  `exp(πi/8)` and dividing by the positive dimension gives `anomalyPhase 1`.
  `AnomalyPhase.anomalyPhase_eq_isingPhase_iff` selects precisely `ν ≡ 1 (mod 16)`.
  This example leaves the general modular-category formula and the geometric Smith map open.
- **The CONDITIONAL common origin** (`CommonOrigin.lean`, W5): the four 16s are now images of ONE
  *genuine* ℤ₁₆ — the Pin⁺ bordism group `Omega4PinPlusBordism` (a real `Quotient`, `≃+ ZMod 16`,
  `[RP⁴]` of *exact* order 16, Kirby–Taylor 1990) — under explicit maps, with **Rokhlin and Kitaev
  reading it identically, pointwise** (`rokhlin_reads_kitaev`: `signatureMod16 ∘ smith ∘ kitaevClass
  = id`). This is the genuine map-composition that replaces the bare enumeration `sixteen_convergence_full`
  — **conditional** on the disclosed `SmithInflow` tracked input (the Smith homomorphism's ℤ₁₆-level
  content; inhabited by `substrateSmithInflow`; a hypothesis, NOT an axiom).
- **W6 (`SpinZ4Bordism5.lean`) — the Smith map CONSTRUCTED (hypothesis-level only).** W6 builds the
  `Ω₅^{Spin-ℤ₄}` bordism group as a thin `Quotient ≃+ ZMod 16` and `smithHom : Ω₅ → Ω₄^{Pin⁺}` as a
  *constructed* `AddEquiv`, so `sixteen_convergence_common_origin_via_constructed_smith` states the
  chain SM → Ω₅ → Smith → Ω₄ with **no abstract Lean hypothesis**. **This is a hypothesis-level change,
  NOT a geometric one** (a 2026-06-14 adversarial review caught and corrected the original "discharged /
  unconditional" overclaim): the thin Ω₅ substrate has a faithfulness gap **larger** than the Pin⁺ side
  (the Dai–Freed invariant is ℤ₁₆-native), so the geometric Ω₅/Smith remain absent.

**Still NOT proved (the wall):** the *geometric* construction — the `Ω₅^{Spin-ℤ₄}` bordism group from
manifolds + the η-invariant, the geometric Smith map, and the Dai–Freed functor — is Mathlib-absent
(Phase 5q.E roadmap §"Walls"; the η-side needs the Dirac-operator spectral machinery, also absent).
W6's `smithHom` is a *substrate* construction, not the geometric map; "no Lean hypothesis" ≠
"geometrically unconditional." So the honest status: from "bare enumeration" → "ℤ₁₆-level genuine
map-composition, constructed at the substrate level, with the geometric faithfulness tracked." It still
**constrains, does not derive** (the SM is the *trivial* class among 16; `[RP⁴]` is the shared generator;
many theories share this ℤ₁₆). None of this touches the independent 3-generation headline.

## 3.6 The FINITE A(1)-Ext upper bound + the `SmithInflow` DISCHARGE (Phase 5q.F, 2026-06-14)

Phase 5q.F **discharges** the opaque `SmithInflow` hypothesis of 5q.E into the **axiom-stratified
framework** (Phase-5a chirality-wall feasibility l.57/100: "the finite A(1)-Ext *partially discharges*
the cobordism axiom"): `Ω₄^{Pin⁺} ≅ ℤ/16` is pinned by two **finite** bounds + **ONE** disclosed
topological Prop, with the `ℤ/16` cardinality read off a **decidable F₂-linear-algebra** computation.
All kernel-pure; fresh-context adversarial review = **GENUINE discharge, NOT a rename** (no CRITICAL
issues — the binder is gone, the `16` is from finite content, the disclosed surface is one Prop).

- **Lower bound `≥ 16` — the finite η-surrogate, NO APS** (`GuillouMarinBridge.lean`): the Pin⁺ ℤ/16
  class reduces mod 8 to the surface ABK `β(RP²)=(stdQuadratic 1).brown=1`, a **unit** of ℤ/8 (the
  built Gauss-sum invariant, `BrownInvariant.lean`), so the class is odd ⟹ order 16
  (`eta_rp4_finite_surrogate.md`; `∀g` posit-free form `pinPlus_RP4_order16_from_ABK`).
- **Upper bound `≤ 16` — the FINITE height-4 cap** (`PinPlusHeight4.lean`, **`axioms:[]`**, pure
  `decide`): the Pin⁺ Adams column `t−s=4` is the Campbell `δ=·h₀` cokernel (`finite_height4_cap.md`,
  Route A, machine-verified). The capped tower is the **RP^∞₋₁-inserted N-tower, NOT `Ext(K)`** (so the
  false `Ext_4=0` trap is avoided); the δ-source v-tower (`v∈Ext^{3,7}`) kills filtration `s≥4`, leaving
  **survivors `{0,1,2,3}` → height 4 → `ℤ/2⁴ = 16`** (`col4_height_eq_four = 4`). The whole
  `π₀..₄ = ℤ/2,0,ℤ/2,ℤ/2,ℤ/16` is reproduced by the same δ-rule (cross-validation).
- **The discharge** (`PinPlusDischarge.lean`): `sixteen_convergence_finite_discharge` carries **NO
  `SmithInflow` binder** — only the single disclosed `pin4_abutment`. The `ℤ/16` comes from the finite
  height (`col4_height_eq_four`), not the posited quotient; the old δ-cap (`16·[RP⁴]=0`) is **derived**
  (`deltaCap_of_pin4`). Registry `smith_inflow_z16` reconciled (hypothesis→reduced to `pin4_abutment`).
  The `Ω₅^{Spin-ℤ₄}` side is tied by the Smith iso to the **same** finite `ℤ/16` (`Omega5FiniteIso`).
- **The Smith map's SW-mechanism** (`SymTFT/SmithMechanism.lean`): `w₂(N)=0 ⟹ Pin⁺` (Whitney + Spin-ℤ₄;
  Karoubi binomials) — the geometric content under `smithHom`.

**Honest scope (the axiom-stratified discharge).** The binder is genuinely gone (the discharge's import
closure never touches `SmithInflow`; the old `SmithInflow`-bound theorem is orphaned). The `ℤ/16` is from
finite content (the decidable Ext height). The **single** remaining tracked input is `pin4_abutment` =
**Pontryagin–Thom (`Ω₄^{Pin⁺}=π₄MTPin⁺`) + Adams convergence** — Mathlib-absent (Thom-spectrum /
stable-homotopy), ONE disclosed Prop (NOT an axiom; inhabited at the substrate). It is *logically
equivalent* to the iso `Ω₄≃ZMod 16`, so the win is **where the 16 comes from** (finite Ext, not a posit),
not a weaker iso-assumption. The one-breath rule (§6) stays correct; the convergence still **constrains,
does not derive** the SM (the trivial class); the 3-generation headline is independent.

### 3.6.1 W1 — the finite Adams abutment, UNCONDITIONAL (no disclosed Prop) (2026-06-14)

A scoping pass (`Lit-Search/Phase-5qF/discharge_pin4_abutment_route.md`, route-ranked against a
**direct Mathlib survey**) established the load-bearing calibration: **`Omega4PinPlusBordism` is a
posited `ℤ/16ℤ`** (a one-field `signature:ℤ` quotient with a vacuous Pin⁺ `Prop`-class), **not** the
smooth bordism group; and `pin4_abutment` is *logically equivalent to its own conclusion*. So the
genuine task is to construct an honest object and **derive** `≅ ℤ/16`. Mathlib state (verified directly):
spectra / Thom spectra / Steenrod algebra / Adams SS / Stiefel–Whitney / η / APS — **all ABSENT**;
bordism has only `SingularManifold` objects (no relation/group/Pin–Spin); `spinGroup`/`pinGroup`
algebraic only. Every route to a genuine geometric `Ω₄^{Pin⁺} ≅ ℤ/16` is gated behind deep absent
infrastructure (Route A homotopy stack = 15–25 PY; Route C.2 Smith-LES geometric spine = weeks-to-months,
the critical path).

**W1 brick built (`PinPlusAdamsAbutment.lean`, route C.1, kernel-pure, `axioms:[]`).** The column-`t−s=4`
Adams abutment is now **defined** as the finite height-capped tower `adamsAbutment := ZMod (2^height4)`,
and `adamsAbutmentEquivZMod16 : adamsAbutment ≃+ ZMod 16` is **PROVED outright** from the decidable
`col4_height_eq_four` — **with no hypothesis at all**. This **removes the `Nonempty`-of-the-conclusion
binder** the old `pin4_abutment` carried: the new `PinPlusDischarge.sixteen_convergence_adams_abutment`
headline takes **no binder** (no `SmithInflow`, no `pin4_abutment`). The substance is the **height**
(`col4_height_eq_four`, the explicit δ=·h₀ survivor set `{0,1,2,3}` via `adamsAbutment_card_from_cokernel`);
the `≅ ZMod 16` is the trivial `2⁴=16` consequence.

**Honest residual (precisely scoped, NOT a hypothesis, NOT an axiom).** The *geometric faithfulness* —
that this finite `adamsAbutment` IS the smooth `Ω₄^{Pin⁺}` — is carried as a **documented modeling
definition** in `adamsAbutment`'s docstring (the honest 5q.E `KitaevSixteenFold`/facet-shadow pattern),
to be **DERIVED — not assumed —** by the W4–W6 Smith-LES route (build a genuine bordism-group scaffold
over Mathlib's manifolds-with-boundary, then present `Ω₄^{Pin⁺}` as the Smith image of the classical
groups the project already models: `Ω₂^{Pin⁻}=ℤ/8` via ABK, `Ω₄^{Spin}=ℤ` via Rokhlin). `pin4_abutment`
is retained only as that geometric-faithfulness bridge (consumed by `Omega5FiniteIso`). **This module must
never be read as "the geometric Pin⁺ bordism group."** Wave plan: W1 ✅ · W2 (built ABK lower bound,
posited-signature-free) · W3 (Kreck-α upper arithmetic) · W4–W6 (Smith-LES geometric spine — its own
sub-program, weeks).

### 3.6.2 W4–W6 — the GEOMETRIC discharge COMPLETE on the genuine carrier (2026-06-15)

The W4–W6 Smith-LES geometric spine is **BUILT**, discharging the geometric-faithfulness residual §3.6.1
deferred: `Ω₄^{Pin⁺} ≅ ℤ/16` is now DERIVED on a genuine bordism-group object.

- **W4 (genuine carrier):** `TangentialDataBordism.DataBordismGrp ξ` — the `Quot` of structured
  `SingularManifold`s over Mathlib manifolds-with-boundary, a genuine `AddCommGroup` (`BordismGroup.lean`'s
  collar/injection encoding sidesteps the boundary-as-manifold TODO). NOT the `signature:ℤ` quotient.
- **W5 (Smith map):** `SmithIsomorphism.smithDataHom : DataBordismGrp ξ_{Spin-ℤ₄} →+ DataBordismGrp ξ_{Pin⁺}`
  — the DR `Smith_sequence.md` §5.2 typed homomorphism with the SW-relations (`smith_w2_vanishes`,
  `w₂(N)=w₂(M)−a²=0`) as operative content, de-thinned with the genuine manifold layer
  `smithImageSingularManifold` (this phase's regular-value theorem: `PD(a)` a real codim-1
  `SingularManifold` over an arbitrary compact boundaryless base `M`). Generator witness `s[ℝP⁵]=[ℝP⁴]`.
- **W6 (iso):** `PinPlusGenuineCarrierIso.pinPlus_genuine_carrier_iso_zmod16` derives `≅ ℤ/16` on the genuine
  carrier via the Smith sandwich (`order-16 + |G|≤16 ⟹ cyclic`), from the single disclosed
  `PinPlusBordismLandmark` = the OBJECTIVE-permitted Brown/ABK order-16 + height-4 `≤16` finite inputs; the
  UNCONDITIONAL form is the ABK-grade quotient iso `dataBordism_quotient_abk_equiv_zmod16`.

**Retirement (criterion 4):** `PinPlusDischarge.sixteen_convergence_genuine_carrier` +
`Omega5Finite.omega5_quotient_iso_zmod16_genuine_carrier` re-point the discharge onto the genuine carrier;
`pin4_abutment` / `Omega4PinPlusBordism` / the `adamsAbutment` modeling def are DEMOTED to finite-substrate
corollaries — **no load-bearing modeling DEFINITION remains for the geometric ℤ/16.**

**Honest scope (unchanged from this doc's framing — NOT a unification claim).** The genuine carrier retains
the unoriented-bordism *floor* (Mathlib has no `w₂` of a `SingularManifold`), so the UNCONDITIONAL genuine
content is the ABK-grade QUOTIENT iso; the full-carrier iso carries the one disclosed finite-input landmark
(the height-4 cap — the "16" is irreducibly a cited spectral-sequence fact, NOT derivable from a LES of
elementary groups). **The four-16 convergence of §3 remains an enumeration** connected by spin-bordism — the
genuine-carrier Pin⁺ ℤ/16 here is *one* of those 16s built genuinely, NOT a "formally verified unification."
Fresh adversarial review (2026-06-15) = GENUINE, no must-fix. The "weeks" W4–W6 estimate resolved in-session
(LOE posture: Mathlib-absence is a brick list, not a wall). Commits `49ad1d2e`→`c1e3365e`; 13144 thm; validate 43/43.

## 4. Proved NOT true (the no-gos — what the discipline caught)

- **Lattice Arf bridge** `σ/8 ≡ Arf(redQuad) mod 2` — **FALSE** (`RokhlinArfNoGo.lean`; E₈: Arf=0, σ/8=1; Arf(redQuad)≡0 on every even-unimodular lattice). The genuine σ/8↔Arf is the *geometric* Guillou–Marin Arf on a characteristic surface, not a lattice invariant.
- **`σ ≡ 0 mod 16` for general even-unimodular lattices** — **FALSE** (E₈, σ=8; `rokhlin_strictly_stronger`, `algebraic_bound_is_8_not_16`). This is *why* Rokhlin needs a smooth-topological input.
- **Cautionary precedent:** a claimed `dim Ext⁴_{A(1)} = 16` was, on computation, actually **3** (`RokhlinBridge.lean:280`). A fifth "16" that evaporated — same pattern as the Arf bridge.

## 5. What a genuine convergence would mean (physics)

Underneath, all four 16s are the **mod-16 structure of real K-theory / spin bordism near dim 4** — Bott
periodicity 8 doubled by the quaternionic/reality structure of spinors ("8×2"). At that level a convergence is
not a discovery; it's "it's all KO-theory."

The *meaningful* level is **anomaly theory** (anomaly in d = invertible term in d+1 = bordism invariant). "The
same 16" would mean: **SM anomaly cancellation, which 4-manifolds are smooth-spin (Rokhlin), and (2+1)D
topological-matter classification (Kitaev) are governed by one ℤ₁₆ bordism invariant**, and 16 fermions/generation
are exactly what trivializes it. For the emergent-substrate thesis, the prize version: **the SM matter content
is a topological invariant of the emergent vacuum, not a tunable input** — anomaly inflow from a ℤ₁₆-SPT
substrate *forces* the boundary fermion content (the SymTFT picture, Phase 6r `SMMatterAsSymTFTBoundary`).

**Caveats (load-bearing):** a shared bordism invariant **constrains, it does not derive** (many theories share
ℤ₁₆; it says nothing about couplings/masses/mixings); "all the same 16" is physics **only with the explicit maps**
(Smith homomorphism + the bordism isomorphisms) — the map is the content, the numeral is not; and even proved,
it is a classification statement, not a dynamical mechanism.

## 6. How to say it (one breath)

> *"Three generations follows from the Standard Model's 16 Weyl fermions per generation plus modular invariance —
> that part is machine-verified and uses none of the convergence. Separately, the number 16 recurs in Rokhlin's
> theorem, the ℤ₁₆ global anomaly, and Kitaev's classification; we've now formally shown (`CommonOrigin.lean`) that
> these are images of **one** genuine ℤ₁₆ — the Pin⁺ bordism group — under explicit maps, with Rokhlin and Kitaev
> reading it identically. That common-origin theorem is **conditional**: it rests on a disclosed input, the Smith
> homomorphism, whose isomorphism content is established in the literature but whose geometric construction (and the
> Ω₅^{Spin-ℤ₄} bordism group) is not yet in Mathlib. So we've moved from 'the number 16 recurs' to 'these are one
> ℤ₁₆ under explicit maps, given the cited Smith identification' — and even fully proved it would **constrain, not
> derive** the Standard Model."*

(Framing history. Pre-2026-06-14: "we have not formally proved they share a single origin" — superseded by the
*conditional* common origin. W6 (2026-06-14) then built a thin Ω₅ substrate + a *constructed* Smith map, so the
Lean theorem `sixteen_convergence_common_origin_via_constructed_smith` carries **no abstract hypothesis** — but
that is a **hypothesis-level** change only: the *geometric* Smith map / Ω₅ bordism group from manifolds + the
η-invariant are still Mathlib-absent, and the thin Ω₅ substrate's faithfulness gap is *larger* than the Pin⁺
side's. So the one-breath above stays correct as written. **Do not quote "no Lean hypothesis" as "geometrically
unconditional"** — a 2026-06-14 adversarial review caught exactly that overstatement in W6's first draft and it
was corrected (rename + scoping; this doc, the roadmap, and the `smith_inflow_z16` registry entry are reconciled).)
