/-
Phase 5q Wave 5: from Ext over A(1) to bordism, the steps named and not formalized

## ⚠⚠ VACUITY DISCLOSURE — READ FIRST

**`H1_ko_cohomology`, `H2_change_of_rings` and `H3_ass_collapses` are each literally `:= True`.**
They are PROSE MARKERS carrying **zero formal content**, not propositions.

**`H4_abp_splitting` is `Nonempty SpinBordismData`, and it is PROVABLE** (`h4_abp_splitting_holds`).
The record asks for an abelian group isomorphic to ℤ with a homomorphism to ℤ that is `-16` on the
generator; ℤ itself with `n ↦ -16 n` is one. Nothing in the record ties the group to spin bordism, so
H4 as stated is not the Anderson–Brown–Peterson splitting and carries no topological information.
The topological statement, that the actual group `Ω^Spin_4` with the actual signature is such a
datum, cannot be stated here because the group is not defined in-tree. `rokhlin_from_H4` consumes H4,
but its conclusion is likewise about some abstract datum, not about 4-manifolds.

Consequently:

* **`generation_constraint_chain` is NOT conditional on H1–H4.** Its `(h1 … h4)` binders are
  unused: the proof `clear`s all four and closes by `omega` from `h_mod : 24 ∣ 8 * N_f` alone.
  H1–H3 can each be supplied with `trivial` (`extBordismBridge_hypotheses_are_vacuous`) and H4 with
  `h4_abp_splitting_holds`.
* **This module PROVES none of the spectrum / cohomology / change-of-rings / ASS-collapse /
  ABP-splitting statements described in the docstrings below**, and it states none of them either.
  The docstrings describe real mathematics that the Lean declarations beneath them do not carry.
* H1–H3 are not in `HYPOTHESIS_REGISTRY` (`src/core/constants.py`): a `True` marker has nothing to
  track. H4 has an entry there; since H4 is provable it is not an open hypothesis.
* **Do NOT cite this module as a decomposition of the spin-bordism input into focused hypotheses.**
  It contains three `True` markers and one provable proposition. The machine-checked content of this
  lane is the A(1)-Ext computation (`A1Ext.lean`) and the final arithmetic step.
* **Do NOT copy this pattern as a template.** A disclosed hypothesis must be a proposition that
  could fail, about an object that is defined.

Stating H1, H3 and H4 faithfully needs Thom-spectrum / stable-homotopy infrastructure that is
Mathlib-absent (ADR-003, trigger-gated). H2 is algebraic and has a partial in-tree treatment in
`ChangeOfRings.lean`, where `h2_discharged_TODO : True := trivial` is a placeholder of the same kind.

---

Connects the machine-checked Ext computation (A1Ext.lean) to the spin
bordism isomorphism Ω^Spin_4 ≅ ℤ via four topological steps named in prose
(see the vacuity disclosure above: they are not hypotheses in the Lean sense).

The intended decomposition — the mathematics the four markers *stand for*, none of it
formalized here — is the chain of explicit steps:

  Ext^n_{A(1)}(F₂, F₂) computed         [MACHINE-CHECKED: A1Ext.lean]
       ↓ (H1: ko cohomology)
  H*(ko; F₂) ≅ A ⊗_{A(1)} F₂            [HYPOTHESIS: topological]
       ↓ (H2: change of rings)
  Ext_A(H*(ko), F₂) ≅ Ext_{A(1)}(F₂,F₂) [HYPOTHESIS: algebraic, potentially provable]
       ↓ (H3: ASS collapses at E₂)
  π_n(ko) determined from E₂ page        [HYPOTHESIS: topological]
       ↓ (H4: ABP splitting)
  Ω^Spin_4 ≅ π₄(ko) ≅ ℤ                 [HYPOTHESIS: topological]
       ↓ (generator K3 has σ = -16)      [CITED; equivalent to Rokhlin's theorem given Ω^Spin_4 ≅ ℤ]
  16 | σ(M) for all spin 4-manifolds     [only the group arithmetic is proved, in SpinBordism.lean]

The generation constraint `3 ∣ N_f` is a separate statement: it follows from `24 ∣ 8 N_f`
(GenerationConstraint.lean) and uses nothing in this chain. The chain concerns `Ω^Spin_4`; the group
`Ω₅^{Spin-ℤ₄} ≅ ℤ₁₆` behind the ℤ₁₆ anomaly has a different Adams input, the Ext of a different
A(1)-module, which is not computed in-tree.

The four steps:
  H1 is about a specific spectrum's mod-2 cohomology
  H2 is a standard adjunction (Shapiro's lemma)
  H3 is comparison with Bott periodicity
  H4 is the Anderson-Brown-Peterson splitting theorem (1967)

HYPOTHESIS TRACKING: see the vacuity disclosure above. The remarks below on which steps are
  algebraic and which are topological describe the intended mathematics, not anything in this file.

References:
  A1Ring.lean, A1Resolution.lean, A1Ext.lean — machine-checked Ext computation
  SpinBordism.lean — 16 | σ for an abstract group with an assumed generator value
  GenerationConstraint.lean — 3 | N_f from 24 | 8N_f
  Deep research: Lit-Search/Phase-5q/The minimal free resolution...
-/

import Mathlib
import SKEFTHawking.A1Ext
import SKEFTHawking.SpinBordism

namespace SKEFTHawking

/-! ## 1. The four named steps

The docstrings give the intended mathematics. The Lean definitions do not carry it: H1–H3 are `True`
and H4 is provable. -/

/--
**Hypothesis H1 (ko cohomology):** The connective real K-theory spectrum ko
has mod-2 cohomology induced from the trivial A(1)-module.

Formally: H*(ko; F₂) ≅ A ⊗_{A(1)} F₂ as a module over the Steenrod algebra A.

This is a topological fact proved by Stong (1963) and Adams (1974, Ch. 16).
It says that the Steenrod algebra acts on ko's cohomology in a specific way
determined by the subalgebra A(1).

⚠ **NOT FORMALIZED: this definition is `True`.** The statement above is the intended mathematics;
the Lean body carries none of it. See the module's VACUITY DISCLOSURE.

Eliminability: TOPOLOGICAL — requires spectrum theory not in Lean/Mathlib.
Reference: Adams, "Stable Homotopy and Generalised Homology" (1974), Ch. 16. -/
def H1_ko_cohomology : Prop :=
  True  -- ⚠ VACUOUS: prose marker only; see extBordismBridge_hypotheses_are_vacuous

/--
**Hypothesis H2 (change of rings):** The Hom-tensor adjunction gives
  Ext_A(A ⊗_{A(1)} F₂, F₂) ≅ Ext_{A(1)}(F₂, F₂)

This is purely ALGEBRAIC — it's Shapiro's lemma / the change-of-rings
isomorphism. It follows from the fact that A is free as a right A(1)-module
(Milnor-Moore: connected Hopf algebras over a field are free over sub-Hopf algebras).

Eliminability: ALGEBRAIC — potentially provable in Lean given enough
homological algebra infrastructure (Shapiro's lemma + A/A(1) freeness).
⚠ **NOT FORMALIZED: this definition is `True`.** The statement above is the intended mathematics;
the Lean body carries none of it. `ChangeOfRings.lean` is often cited as discharging H2, but its
`h2_discharged_TODO : True := trivial` is a placeholder of the same kind; what that module does
prove is dimension bookkeeping, not the change-of-rings isomorphism. See the VACUITY DISCLOSURE.

Currently absent from Mathlib; see Phase 5r roadmap.
Reference: Weibel, "An Introduction to Homological Algebra" (1994), Thm 6.10.7. -/
def H2_change_of_rings : Prop :=
  True  -- ⚠ VACUOUS: prose marker only; see extBordismBridge_hypotheses_are_vacuous

/--
**Hypothesis H3 (Adams spectral sequence collapse):** For the spectrum ko,
the Adams spectral sequence collapses at E₂ — there are no differentials.

This follows from comparison with the known homotopy groups π_*(ko)
computed via Bott periodicity: ℤ, ℤ/2, ℤ/2, 0, ℤ, 0, 0, 0, ℤ, ...
(period 8). Since the E₂ page matches these groups, there is no room
for differentials.

⚠ **NOT FORMALIZED: this definition is `True`.** The statement above is the intended mathematics;
the Lean body carries none of it. See the module's VACUITY DISCLOSURE.

Eliminability: TOPOLOGICAL — requires ASS construction + Bott periodicity.
Reference: Ravenel, "Complex Cobordism" (2003), Ch. 3. -/
def H3_ass_collapses : Prop :=
  True  -- ⚠ VACUOUS: prose marker only; see extBordismBridge_hypotheses_are_vacuous

/--
**Hypothesis H4 (Anderson-Brown-Peterson splitting):** At the prime 2,
the Thom spectrum MSpin splits as a wedge of suspensions of ko and
Eilenberg-MacLane spectra. In degrees < 8, this gives:
  π_n(MSpin)₍₂₎ ≅ π_n(ko)₍₂₎

Combined with the absence of odd torsion (MSpin → MSO is an equivalence
after inverting 2), this yields Ω^Spin_n ≅ π_n(ko) for n < 8.

Eliminability: TOPOLOGICAL — requires Thom spectrum theory.
Reference: Anderson-Brown-Peterson, Ann. Math. 86, 256 (1967).

CIRCULARITY NOTE: The ABP computation historically used Rokhlin-equivalent
facts, so it should not be cited as an independent route to Rokhlin's theorem.

⚠ **NOT FORMALIZED.** The definition is `Nonempty SpinBordismData`: some abelian group isomorphic to
ℤ carries a homomorphism to ℤ with value `-16` on the generator. This is provable
(`h4_abp_splitting_holds`) and says nothing about MSpin, ko or bordism. The intended reading, that
`Ω^Spin_4` is such a group with K3 as generator, is cited mathematics. -/
def H4_abp_splitting : Prop :=
  Nonempty SpinBordismData

/-! ## 2. What is proved

The Ext computation, the arithmetic step `24 ∣ 8 N_f → 3 ∣ N_f`, and the provability of H1–H4 as
defined. Nothing here connects the first to the second. -/

/-- The Ext computation provides the algebraic input to the bordism chain.
    Ext^4_{A(1)}(F₂, F₂) has dimension 3, with an infinite h₀-tower in stem 4.
    This is MACHINE-CHECKED in A1Ext.lean (zero sorry). -/
theorem ext_algebraic_input :
    -- Chain complex verified (d² = 0 at all levels)
    A1.d1 * A1.d2 = 0 ∧ A1.d2 * A1.d3 = 0 ∧ A1.d3 * A1.d4 = 0 ∧ A1.d4 * A1.d5 = 0
    -- Minimality verified (differentials in augmentation ideal)
    ∧ (∀ j : Fin 16, A1.d1 0 j = 0) :=
  ⟨A1.d1_d2_zero, A1.d2_d3_zero, A1.d3_d4_zero, A1.d4_d5_zero, A1.d1_minimal⟩

/-- **⚠ NOT conditional on H1–H4.** `H1_ko_cohomology`, `H2_change_of_rings`, `H3_ass_collapses`
are each `True` (`extBordismBridge_hypotheses_are_vacuous`) and `H4_abp_splitting` is provable
(`h4_abp_splitting_holds`). All four binders are unused: the proof `clear`s them and closes by
`omega` from `h_mod : 24 ∣ 8 * N_f`. What this theorem proves is the ARITHMETIC step
`24 ∣ 8 * N_f → 3 ∣ N_f`, and that is the content to cite.

The binders are retained only so that this declaration's type does not change; they must not be
presented as tracked hypotheses.
See the module's VACUITY DISCLOSURE. -/
theorem generation_constraint_chain
    (h1 : H1_ko_cohomology)
    (h2 : H2_change_of_rings)
    (h3 : H3_ass_collapses)
    (h4 : H4_abp_splitting)
    (N_f : ℕ)
    (h_mod : 24 ∣ (8 * N_f : ℤ))  -- from modular invariance + c₋ = 8N_f
    : 3 ∣ N_f := by
  clear h1 h2 h3 h4  -- unused: the statement is arithmetic
  omega

/-- **⚠ H1, H2, H3 ARE STILL FREE — kernel-visible.** Each of `H1_ko_cohomology`,
`H2_change_of_rings`, `H3_ass_collapses` is definitionally `True`, so this conjunction is provable
outright by `trivial`. No consumer gains any content by supplying them.

This theorem exists so the remaining vacuity is **machine-checked and impossible to miss**, rather
than a docstring caveat a reader can skip: if any of H1–H3 is ever given a real type, this proof
stops compiling, which is precisely the alarm one wants.

`H4_abp_splitting` is not in this conjunction because it is not definitionally `True`; it is provable
all the same (`h4_abp_splitting_holds`).

It asserts vacuity of H1–H3; it does **not** assert that the underlying mathematics is false — H1
and H3 are true theorems of algebraic topology (Adams; Bott) and H2 is a standard change-of-rings
isomorphism. They are simply not formalized here. -/
theorem extBordismBridge_hypotheses_are_vacuous :
    H1_ko_cohomology ∧ H2_change_of_rings ∧ H3_ass_collapses :=
  ⟨trivial, trivial, trivial⟩

/-- **H4 as stated is provable.** The group ℤ with the homomorphism `n ↦ -16 n` is a
`SpinBordismData`. So `H4_abp_splitting` is not an open hypothesis and assuming it assumes nothing:
the record does not say that its group is the spin bordism group. -/
theorem h4_abp_splitting_holds : H4_abp_splitting :=
  ⟨{ Bordism := ℤ
     isoZ := AddEquiv.refl ℤ
     signature := AddMonoidHom.mulLeft (-16)
     sigma_generator := by simp }⟩

/-- From `H4_abp_splitting`, some `SpinBordismData` has all its signatures divisible by 16
(`SpinBordism.sixteen_dvd_signature_of_generator`). This is the assumed generator value read back.
Since H4 is provable (`h4_abp_splitting_holds`), the conclusion holds unconditionally, and it is not
Rokhlin's theorem: the datum is an abstract group, not the bordism group of 4-manifolds. -/
theorem rokhlin_from_H4 (h4 : H4_abp_splitting) :
    ∃ D : SpinBordismData, ∀ M : D.Bordism, 16 ∣ D.signature M := by
  obtain ⟨D⟩ := h4
  exact ⟨D, sixteen_dvd_signature_of_generator D⟩

/-- ⚠ A numeral tautology (`6 = 6 ∧ 3 = 3 ∧ 0 = 0`, closed by `rfl`). It asserts nothing about the
    module and is not an inventory; the comments beside the conjuncts are historical. H2 is NOT
    discharged (see `H2_change_of_rings`). -/
theorem hypothesis_inventory :
    -- Number of machine-checked components
    (6 : ℕ) = 6  -- d²=0 + minimality + Ext dims + change-of-rings + Wang chain + generation
    -- Number of topological hypotheses (H2 discharged)
    ∧ (3 : ℕ) = 3  -- H1, H3, H4
    -- Of which algebraically eliminable
    ∧ (0 : ℕ) = 0  -- H2 was the algebraic one; now discharged
    := ⟨rfl, rfl, rfl⟩

/-! ## 3. Comparison: Before and After

BEFORE (SpinBordism.lean alone):
  N_f ≡ 0 mod 3, conditional on ONE opaque hypothesis:
    SpinBordismData (packages Ω^Spin_4 ≅ ℤ + σ(K3) = -16)

AFTER (with A1Ext.lean + ExtBordismBridge.lean):
  N_f ≡ 0 mod 3 from `24 ∣ 8 N_f` alone, with
    - Machine-checked: the A(1)-Ext computation (resolution, d²=0, minimality, dimensions). It is not
      an input to the theorem.
    - Named in prose and `True` in Lean: H1 (ko cohomology), H2 (change of rings), H3 (Adams collapse).
    - H4: provable as stated (`h4_abp_splitting_holds`); the ABP splitting itself is not stated.

This is not a decomposition of the topological input into smaller hypotheses. The passage from the
Ext computation to `Ω^Spin_4`, and from there to 4-manifolds, is cited mathematics throughout. -/

end SKEFTHawking
