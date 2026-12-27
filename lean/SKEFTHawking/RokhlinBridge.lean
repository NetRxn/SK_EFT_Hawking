/-
Phase 5b Wave 6: Rokhlin Bridge, an enumeration of four occurrences of 16

The number 16 appears in four places:
  1. SM Weyl fermion count: 16 components per generation (SMFermionData.lean)
  2. Z₁₆ bordism: Ω₅^{Spin^{Z₄}} ≅ Z₁₆ (Z16Classification.lean)
  3. Rokhlin's theorem: σ(M) ≡ 0 mod 16 for closed smooth spin 4-manifolds
  4. Kitaev's 16-fold way: Z₁₆ classification of topological superconductors

What this module contains:
  - `SpinManifold4`, a record holding one integer called `signature`. It is not a manifold.
  - `sixteen_enumeration_of_rokhlin_hyp`: the four statements side by side, with Rokhlin's theorem
    replaced by a hypothesis on that record and returned unchanged as a conjunct. The hypothesis is
    false (`not_forall_sixteen_dvd_signature`), so the theorem is vacuous. It does not prove
    Rokhlin's theorem and does not show that the four 16s have a common origin.
  - Arithmetic about 8, 16 and 24 used in the generation constraint.

Rokhlin's theorem is cited, not formalized, anywhere in this repository.

References:
  Rokhlin, Dokl. Akad. Nauk SSSR 84, 221 (1952)
  Kitaev, AIP Conf. Proc. 1134, 22 (2009)
  Freed-Hopkins, arXiv:1604.06527 (2021) — spin bordism computations
  SMFermionData.lean — total_components_with_nu_R = 16
  Z16Classification.lean — Z₁₆ anomaly classification
  ModularInvarianceConstraint.lean — 24 | c₋ framing anomaly
-/

import Mathlib
import SKEFTHawking.SMFermionData
import SKEFTHawking.Z16AnomalyComputation
import SKEFTHawking.ModularInvarianceConstraint
import SKEFTHawking.KitaevSixteenFold

namespace SKEFTHawking

/-! ## 1. Rokhlin's theorem (cited, not formalized)

Rokhlin's theorem (1952): if M is a closed, oriented, smooth, spin 4-manifold, then its signature
σ(M) is divisible by 16. Modern proofs: Freedman–Kirby (1978), Guillou–Marin (1986), and via the
evenness of the Â-genus (Atiyah–Singer). It is not an axiom here and it is not proved here; it
is not stated for manifolds either: `sixteen_enumeration_of_rokhlin_hyp` assumes its analogue for a bare
integer record, which is false.
-/

/--
A record holding a single integer, named `signature`. It stands in for the signature of a closed
smooth spin 4-manifold, but it carries no manifold, no intersection form and no constraint: every
integer is the `signature` of some `SpinManifold4`. A hypothesis `∀ M : SpinManifold4, 16 ∣ M.signature`
is therefore false as stated (take `signature := 1`), so theorems that assume it are vacuous.
-/
structure SpinManifold4 where
  /-- The signature σ(M) of the intersection form on H₂(M; ℤ) -/
  signature : ℤ

/-! ## 2. The "16 Convergence" -/

/--
**Enumerates** four independent occurrences of the number 16 in physics
and topology. This theorem does NOT prove their mathematical equivalence.

The four occurrences:

1. **SM Weyl count:** 16 left-handed Weyl components per generation
   (Q_L=6, ū_R=3, d̄_R=3, L=2, ē_R=1, ν̄_R=1)

2. **Z₁₆ bordism:** The bordism group Ω₅^{Spin^{Z₄}} ≅ Z₁₆ classifies
   global anomalies of spin manifolds with Z₄ symmetry
   (García-Etxebarria–Montero 2019). Not formalized here — enters as
   external cobordism fact, see `Z16AnomalyComputation.dai_freed_spin_z4`.

3. **Rokhlin signature:** σ(M) ≡ 0 mod 16 for spin 4-manifolds
   (Rokhlin 1952). Represented by the hypothesis `h_rokhlin` on `SpinManifold4`. Because `SpinManifold4`
   is a bare integer record, `h_rokhlin` is false (`not_forall_sixteen_dvd_signature`),
   so this theorem holds vacuously; the version whose third conjunct is satisfiable is
   `sixteen_enumeration_given_two_dvd` in `SpinRokhlinInterface.lean`.

4. **Kitaev 16-fold way:** for 2+1D class-D superconductors with Chern number ν, the anyon theory
   obtained by gauging fermion parity depends on ν mod 16 (Kitaev 2006), while c₋ = ν/2 depends on
   ν itself. Its arithmetic core is formalized in `KitaevSixteenFold.lean` and enters conjunct 4.

**Structural caveat — what the Lean statement actually proves.**

The four conjuncts of the conclusion are:
- Conjunct 1 (substantive): `Σ components_f = 16` — the SM Weyl count
  theorem, sourced from `total_components_with_nu_R`.
- Conjunct 2 (trivial):    `(16 : ZMod 16) = 0` — arithmetic tautology
  discharged by `decide`.
- Conjunct 3 (echo):       `∀ M, 16 ∣ σ(M)` — verbatim restatement of
  the hypothesis `h_rokhlin`.
- Conjunct 4 (substantive): `∀ ν, c₋(ν + 16) = c₋(ν) + 8` — the Kitaev
  16-fold-way periodicity, sourced from
  `Kitaev16.kitaevCentralCharge_period16`. Until 2026-08-14 this slot
  carried a retyped copy of conjunct 1 (`Σ components_f = (16 : ℕ)`),
  which asserted the same fact twice and left the Kitaev context — the
  one the enumeration is named for — absent from the statement.

The theorem therefore records, in the proof assistant, that the numeral
"16" appears in these four contexts. It does NOT demonstrate a common
origin. The actual mathematical connection between the four 16s
(SM Weyl ↔ Rokhlin ↔ ℤ₁₆ cobordism ↔ Kitaev) is established
externally by Wang (2024) via the string bordism ℤ₂₄ class and the
associated Smith homomorphism; formalizing that connection would
require cobordism theory that is not currently in Mathlib.

**This theorem is vacuous and must not be cited as evidence. Papers that mention it MUST describe
it as an enumeration with an unsatisfiable hypothesis, not a formal unification.** Suggested phrasing: "formally recorded" or
"enumerated in Lean", never "formally verified convergence".
-/
theorem sixteen_enumeration_of_rokhlin_hyp
    (h_rokhlin : ∀ M : SpinManifold4, (16 : ℤ) ∣ M.signature) :
    -- SM Weyl count = 16
    (∑ f : SMFermion, components f) = 16 ∧
    -- Z₁₆ modulus
    (16 : ZMod 16) = 0 ∧
    -- Rokhlin divisor (conditional)
    (∀ M : SpinManifold4, (16 : ℤ) ∣ M.signature) ∧
    -- Kitaev 16-fold way: the chiral central charge has period 16 in ν (mod 8)
    (∀ ν : ℤ, Kitaev16.kitaevCentralCharge (ν + 16)
        = Kitaev16.kitaevCentralCharge ν + 8) :=
  ⟨total_components_with_nu_R, by decide, h_rokhlin,
   Kitaev16.kitaevCentralCharge_period16⟩

@[deprecated (since := "2026-12-27")]
alias sixteen_convergence_full := sixteen_enumeration_of_rokhlin_hyp

/-! ## 3. Arithmetic of 8, 16 and 24 -/

/-- `lcm(8, 24) = 24`. -/
theorem twenty_four_as_lcm : Nat.lcm 8 24 = 24 := by decide

/-- `24 = 8 × 3` with coprime factors; this is what turns `24 ∣ 8 N_f` into `3 ∣ N_f`. -/
theorem twenty_four_coprime_factors : Nat.Coprime 8 3 := by decide

/--
Some `SpinManifold4` record has `signature = -16`. Since the record is a bare integer this is
immediate and says nothing about manifolds. The fact it is named after, that the K3 surface is a
closed smooth spin 4-manifold with σ = −16, so that Rokhlin's bound is attained, is cited and not
formalized here. (The K3 lattice itself is in-tree: `PinPlusKTLemma53Wave.k3Spin`.)
-/
theorem spinManifold4_signature_neg_sixteen_exists : ∃ M : SpinManifold4, M.signature = -16 :=
  ⟨⟨-16⟩, rfl⟩

/-- The hypothesis `∀ M : SpinManifold4, 16 ∣ M.signature` is false: the record admits any integer. -/
theorem not_forall_sixteen_dvd_signature : ¬ ∀ M : SpinManifold4, (16 : ℤ) ∣ M.signature := by
  intro h
  have h1 : (16 : ℤ) ∣ 1 := h ⟨1⟩
  omega

@[deprecated (since := "2026-12-27")]
alias rokhlin_sharp := spinManifold4_signature_neg_sixteen_exists

/--
The arithmetic fact `8 ∣ 16`. Context, cited and not formalized: an even unimodular form has
`8 ∣ σ` (van der Blij; proved in-tree as `eight_dvd_latticeSig`), and the `E₈` form has `σ = 8`.
Freedman's `E₈` manifold is a closed topological spin 4-manifold with that form; it has no smooth
structure, which is what Rokhlin's theorem excludes. (The signature of a general oriented
4-manifold need not be divisible by 8: `CP²` has `σ = 1`.)
-/
theorem hirzebruch_weaker : (8 : ℤ) ∣ (16 : ℤ) := ⟨2, by ring⟩

theorem rokhlin_strictly_stronger : ¬((16 : ℤ) ∣ (8 : ℤ)) := by omega

/-! ## 4. Connection to the generation constraint -/

/--
`24 ∣ 8 N_f` implies `3 ∣ N_f` (`generation_mod3_constraint`, restated).

The hypothesis is the framing condition `24 ∣ c₋` with `c₋ = 8 N_f`, the value for sixteen Weyl
fermions per generation (`WangBridge`). The factor of three comes from `24 = 8 × 3` alone. Rokhlin's
theorem is not used, and neither `16 ∣ σ` nor any other statement about 4-manifolds supplies it.
-/
theorem topological_generation_path (N_f : ℕ) (hN : 0 < N_f)
    (h_framing : (24 : ℤ) ∣ 8 * ↑N_f) : 3 ∣ N_f :=
  generation_mod3_constraint N_f hN h_framing

/-- The arithmetic facts `16 / 8 = 2` and `24 / 8 = 3`. The two quotients are unrelated: the first
is the extra factor in Rokhlin's theorem over `8 ∣ σ`, the second is the factor behind `3 ∣ N_f`. -/
theorem gap_8_to_16 : (16 : ℕ) / 8 = 2 ∧ 24 / 8 = 3 := by decide

/--
For N_f generations, the gravitational anomaly index in Z₁₆ is:
  ν = 16 × N_f ≡ 0 mod 16 (always vanishes with ν_R)
  ν = 15 × N_f mod 16 (without ν_R — vanishes iff 16 | 15N_f iff 16 | N_f)

With ν_R the Z₁₆ anomaly cancels for every N_f, so it gives no constraint and the framing condition
(3 | N_f) is the only one. Without ν_R it requires 16 | N_f; the framing condition then changes too
(see `constraints_without_nu_R`).
-/
theorem z16_anomaly_always_cancels_with_nu_R (N_f : ℕ) :
    (16 * N_f : ZMod 16) = 0 := by
  have : (16 : ZMod 16) = 0 := by decide
  rw [show (16 : ZMod 16) * (N_f : ZMod 16) = (0 : ZMod 16) * (N_f : ZMod 16) from by rw [this]]
  ring

/--
Without ν_R (15 components per generation): the Z₁₆ anomaly vanishes iff 16 | N_f.

PROVIDED SOLUTION
15 * N_f ≡ -N_f mod 16 (since 15 ≡ -1). So 15*N_f ≡ 0 mod 16 iff N_f ≡ 0 mod 16.
Use ZMod.natCast_zmod_eq_zero_iff_dvd.
-/
theorem z16_anomaly_without_nu_R (N_f : ℕ) :
    (15 * N_f : ZMod 16) = 0 ↔ (16 : ℕ) ∣ N_f := by
  have h15 : (15 : ZMod 16) = -1 := by decide
  constructor
  · intro h
    rw [show (15 : ZMod 16) * (N_f : ZMod 16) = -(N_f : ZMod 16) from by rw [h15]; ring] at h
    rw [neg_eq_zero] at h
    exact (ZMod.natCast_eq_zero_iff N_f 16).mp h
  · intro h
    rw [show (15 : ZMod 16) * (N_f : ZMod 16) = -(N_f : ZMod 16) from by rw [h15]; ring]
    rw [neg_eq_zero]
    exact (ZMod.natCast_eq_zero_iff N_f 16).mpr h

/-! ## 5. Bott periodicity and the remaining arithmetic -/

/-- The arithmetic fact `8 * 2 = 16`. Real Bott periodicity has period 8 and is part of the background
to several of the sixteens listed above; no such connection is stated or proved here. -/
theorem bott_period : 8 * 2 = (16 : ℕ) := by norm_num

/-! ### With and without right-handed neutrinos

`N_f` generations carry `n = 16N_f` Majorana–Weyl fermions with `ν_R` and
`n = 15N_f` without. The conditions on `n` are proved one by one in
`EvenUnimodularRanks.lean` (`with_nuR_conditions`, `without_nuR_conditions`):

* `16 ∣ n` (ℤ₁₆ anomaly) always holds with `ν_R`, and is `16 ∣ N_f` without.
* `24 ∣ n` (the framing condition of the fermionic theory) is `3 ∣ N_f` with
  `ν_R`, and `8 ∣ N_f` without.

So the smallest count is 3 with `ν_R` and 16 without, and three generations
satisfy both conditions only with `ν_R`. -/

/-- With `ν_R` the two conditions together are `3 ∣ N`. -/
theorem constraints_with_nu_R (N : ℕ) :
    (16 ∣ 16 * N ∧ 24 ∣ 16 * N) ↔ 3 ∣ N := by omega

/-- Without `ν_R` the two conditions together are `16 ∣ N`, the `ℤ₁₆` condition
alone: it implies `24 ∣ 15N`, and `N = 8` shows that the converse fails. -/
theorem constraints_without_nu_R :
    (∀ N : ℕ, (16 ∣ 15 * N ∧ 24 ∣ 15 * N) ↔ 16 ∣ N) ∧
      (24 ∣ 15 * 8 ∧ ¬ 16 ∣ 15 * 8) :=
  ⟨fun N => by omega, by decide⟩

/--
The arithmetic fact `lcm(16, 3) = 48`. It is NOT the constraint on `N_f` without right-handed
neutrinos. That reading combined `16 ∣ N_f` (Z₁₆, fifteen components) with `3 ∣ N_f`, but `3 ∣ N_f`
was derived from `c₋ = 8 N_f`, the sixteen-component value.

With fifteen components per generation the conditions are (`constraints_without_nu_R`):
  * Z₁₆ anomaly: `16 ∣ 15 N_f`, that is `16 ∣ N_f`;
  * framing of the fermionic theory: `24 ∣ 15 N_f`, that is `8 ∣ N_f`, which the first implies.
Together they are `16 ∣ N_f`, so the smallest positive solution is 16, not 48. Three generations
without right-handed neutrinos are excluded by either condition alone.
-/
theorem lcm_sixteen_three :
    Nat.lcm 16 3 = 48 := by decide

/-! ## 6. Module summary

  - An enumeration of four occurrences of 16, with Rokhlin's theorem as a hypothesis on a bare
    integer record (`sixteen_enumeration_of_rokhlin_hyp`, vacuous by `not_forall_sixteen_dvd_signature`).
  - Z₁₆ residues: `z16_anomaly_always_cancels_with_nu_R` and `z16_anomaly_without_nu_R`
    (`15 N_f = 0` in `ZMod 16` iff `16 ∣ N_f`).
  - Arithmetic: `24 ∣ 8 N_f → 3 ∣ N_f`, and small facts about 8, 16, 24 and 48.
-/

end SKEFTHawking
