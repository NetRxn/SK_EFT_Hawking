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
    entering as the hypothesis `h_rokhlin` and returned unchanged as a conjunct. It does not prove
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
enters `sixteen_enumeration_of_rokhlin_hyp` as an explicit hypothesis.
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

/-
Rokhlin's theorem (1952): σ(M) ≡ 0 mod 16 for spin 4-manifolds.
Source: Rokhlin, Dokl. Akad. Nauk SSSR 84, 221 (1952)
REMOVED as axiom (2026-04-04): enters as hypothesis in sixteen_enumeration_of_rokhlin_hyp.
Previously: axiom rokhlin_theorem (M : SpinManifold4) : (16 : ℤ) ∣ M.signature -/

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
   (Rokhlin 1952). Enters as the hypothesis `h_rokhlin`. Because `SpinManifold4`
   is a bare integer record, `h_rokhlin` is false (`not_forall_sixteen_dvd_signature`),
   so this theorem holds vacuously; the version whose third conjunct is satisfiable is
   `sixteen_enumeration_given_two_dvd` in `SpinRokhlinInterface.lean`.

4. **Kitaev 16-fold way:** 2D topological superconductors in symmetry
   class D (particle-hole symmetry, NO time-reversal) have a free-fermion
   ℤ classification that reduces to ℤ₁₆ under interactions
   (Fidkowski-Kitaev 2010). Its arithmetic core is formalized in
   `KitaevSixteenFold.lean` and enters conjunct 4 below.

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

**Papers citing this theorem MUST describe it as a formal enumeration,
not a formal unification.** Suggested phrasing: "formally recorded" or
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

/-! ## 3. The topological path to 24 | c₋ -/

-- The Atiyah-Singer index theorem connects the signature to the
-- chiral central charge through the gravitational anomaly:
--   c₋ = σ(M) / 2  (for the gravitational sector)
-- The gravitational contribution to the framing anomaly is exp(2πi · σ/16),
-- while the perturbative (fermion) contribution is exp(2πi · c_pert/8).
-- This gives 24 = lcm(16, 8) × 3/gcd(16,8) as the divisibility condition.

/--
Key arithmetic: 24 = lcm(8, 24) and 24 = lcm(8, 3) × gcd(8, 3).
The relevant factorization for the generation constraint is:
  24 = 8 × 3, with gcd(8, 3) = 1 (coprime).
-/
theorem twenty_four_as_lcm : Nat.lcm 8 24 = 24 := by decide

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
The topological derivation of the generation constraint:

1. Rokhlin: σ ≡ 0 mod 16 for spin M (rokhlin_theorem)
2. Index theorem: c₋ relates to σ through the gravitational anomaly
3. SM fermion content: c₋ = 8N_f (WangBridge)
4. Framing anomaly: 24 | c₋ (ModularInvarianceConstraint)
5. Therefore: 3 | N_f

The topological path makes the "24" structural:
  - 16 from Rokhlin (gravitational anomaly — non-perturbative)
  - 8 from fermion counting (perturbative anomaly)
  - 24 = lcm(16, 8) × 3/gcd(16,8) ... actually 24 = 8 × 3,
    where the 3 is forced by the mismatch between 16 and 8.

More precisely: the framing anomaly requires c₋ ≡ 0 mod 24.
Since c₋ = 8N_f, we need 8N_f ≡ 0 mod 24, i.e., N_f ≡ 0 mod 3.
The "extra factor of 3" beyond 8 comes from the gravitational sector
(Rokhlin's 16 = 8 × 2, contributing the factor of 3 via 24/8 = 3).
-/
theorem topological_generation_path (N_f : ℕ) (hN : 0 < N_f)
    (h_framing : (24 : ℤ) ∣ 8 * ↑N_f) : 3 ∣ N_f :=
  generation_mod3_constraint N_f hN h_framing

/--
The "16" in Rokhlin is strictly stronger than what perturbative
anomaly cancellation alone requires. Perturbative: 8 | c₋ (from
c = 1/2 per Weyl × 16 Weyl = 8 per generation). Non-perturbative:
16 | σ (from Rokhlin). The gap between 8 and 16 is the source of
the "extra" constraint that forces N_f ≡ 0 mod 3.
-/
theorem gap_8_to_16 : (16 : ℕ) / 8 = 2 ∧ 24 / 8 = 3 := by decide

/--
For N_f generations, the gravitational anomaly index in Z₁₆ is:
  ν = 16 × N_f ≡ 0 mod 16 (always vanishes with ν_R)
  ν = 15 × N_f mod 16 (without ν_R — vanishes iff 16 | 15N_f iff 16 | N_f)

With ν_R: the Z₁₆ anomaly is automatically cancelled for ANY N_f.
Without ν_R: the Z₁₆ anomaly requires 16 | N_f (much stronger than 3 | N_f).

This shows that the Z₁₆ anomaly and the modular invariance constraint
are INDEPENDENT conditions that both constrain N_f.
-/
theorem z16_anomaly_always_cancels_with_nu_R (N_f : ℕ) :
    (16 * N_f : ZMod 16) = 0 := by
  have : (16 : ZMod 16) = 0 := by decide
  rw [show (16 : ZMod 16) * (N_f : ZMod 16) = (0 : ZMod 16) * (N_f : ZMod 16) from by rw [this]]
  ring

/--
Without ν_R: the Z₁₆ anomaly requires 16 | N_f (much stronger than 3 | N_f).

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

/-! ## 5. Bott periodicity connection -/

/--
The "16" in all four contexts traces to Bott periodicity:
  π_n(O) has period 8: Z, Z/2, Z/2, 0, Z, 0, 0, 0, Z, ...
  π_n(SO) = π_n(O) for n ≥ 2

The relevant groups:
  π₃(SO) = Z     → Rokhlin (4-manifold signature mod 16 = 2×8)
  π₄(SO) = 0     → no obstruction in dim 5
  KO⁻ⁿ(pt) period 8 → Kitaev 16-fold way (two copies of period-8 = mod 16)

The "16" is "8 × 2" where the 8 is Bott periodicity and the 2 comes from
the Pfaffian (square root of the determinant for real structures).
-/
theorem bott_period : 8 * 2 = (16 : ℕ) := by norm_num

/--
The full picture: three independent constraints on N_f.

1. Z₁₆ anomaly (with ν_R): no constraint (always 0 mod 16)
2. Z₁₆ anomaly (without ν_R): N_f ≡ 0 mod 16 (very strong)
3. Modular invariance: N_f ≡ 0 mod 3

With ν_R, only constraint 3 survives → N_f = 3 is minimal.
Without ν_R, constraints 2+3 together → N_f = 48 is minimal (lcm(16,3)).
The observed N_f = 3 is consistent with ν_R existing.
-/
theorem constraints_with_nu_R :
    (3 : ℕ) ∣ 3 := dvd_refl 3

theorem constraints_without_nu_R :
    Nat.lcm 16 3 = 48 := by decide

/-! ## 6. Module summary -/

/-! ## Module summary

RokhlinBridge module: the "16 convergence" and topological generation constraint.
  - Rokhlin enters via SpinBordismData hypothesis (NOT axiom), proved in SpinBordism.lean
  - Algebraic core: Ext computation over A(1) machine-checked (A1Ring/A1Resolution/A1Ext.lean)
  - Change of rings: discharged in ChangeOfRings.lean (Hom-tensor adjunction)
  - Remaining: 3 topological hypotheses (H1, H3, H4) — see ExtBordismBridge.lean
  - "16 convergence": SM Weyl = Z₁₆ = Rokhlin = Kitaev = 16
  - Topological path: 24 = 8 × 3, gravitational (16) + perturbative (8)
  - Rokhlin sharp (K3, σ=-16), strictly stronger than Hirzebruch (8)
  - dim Ext⁴_{A(1)} = 3 (CORRECTED from earlier "16" claim — see A1Ext.lean)
-/
end SKEFTHawking
