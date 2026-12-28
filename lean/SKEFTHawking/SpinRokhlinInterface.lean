/-
Even unimodular forms with an assumed extra factor of two in the signature

WHAT THIS MODULE PROVES. For an even unimodular integer form, `8 ∣ σ` is a theorem
(`RokhlinHMRankFour.eight_dvd_latticeSig`, van der Blij), derived from even-unimodularity by
Hasse–Minkowski `[HM]` (rank-4 quaternary route) and theta-modularity `[Θ]` for the definite case.
The record `EvenUnimodularFormWithTwoDvd` below carries such a form together with the ASSUMPTION
`topo : 2 ∣ σ/8`, and `EvenUnimodularFormWithTwoDvd.sixteen_dvd_sig` combines the two into `16 ∣ σ`.

WHAT IT DOES NOT PROVE. Given `8 ∣ σ`, the field `topo` is equivalent to `16 ∣ σ`. So
`sixteen_dvd_sig` is the arithmetic step "8 ∣ σ and 2 ∣ σ/8 give 16 ∣ σ" and nothing more: it is not
Rokhlin's theorem, conditional or otherwise, because its hypothesis is its conclusion. Rokhlin's theorem
(the intersection form of a closed smooth spin 4-manifold has `16 ∣ σ`) is cited, not formalized here.
The record contains no manifold, no smooth structure and no spin structure; it is lattice data only.
`E₈` is an even unimodular form with `σ = 8`, so `topo` fails for it and cannot follow from the other
fields (`RokhlinArfNoGo.lean` shows the lattice Arf invariant does not supply it either).

WHERE THE ASSUMPTION WOULD COME FROM. For the intersection form of a closed smooth spin 4-manifold the
factor is supplied by the evenness of the Â-genus (Atiyah–Singer) or by the Guillou–Marin /
Freedman–Kirby characteristic-surface congruence. `GMRokhlinDischarge.lean` and
`CharSurfaceRokhlinAssembly.lean` derive `topo` from that congruence together with
`β = 0` or the characteristic-surface leaf hypotheses, all assumed there. Given `β = 0` or those leaf
hypotheses, the congruence is equivalent to `16 ∣ σ`.

The signature is the genuine `latticeSig form` (`LatticeSignature.lean`), not a free integer.

STATUS of the unconditional half: the two inputs to `8 ∣ σ` are in-tree, Hasse–Minkowski
(`RokhlinHMRankFour.hasWeakIsotropicVector`, all ranks) and theta-modularity (definite `8 ∣ rank`).
The full classification EXISTENCE statement (every even unimodular form ≅ `E₈^a ⊕ (−E₈)^b ⊕ H^c`) is
NOT in-tree: the σ = 0 case is (`HyperbolicNormalForm.exists_hyperbolic_congr`), the definite branch
stops at the `8 ∣ rank` divisibility (see `docs/dev-loops/Phase5qH/KUMMER_K4K10_DESIGN.md` §K8b).
An independent proof of the congruence `σ ≡ 0 (mod 8)` exists in the Tau Ceti library via Milgram's
formula.

See docs/roadmaps/Phase5qB_SpectraFreeSpinBordism_Roadmap.md (Waves B3, B4) and
docs/dev-loops/Phase5qB/LAB_NOTEBOOK.md.
-/

import SKEFTHawking.AlgebraicRokhlin
import SKEFTHawking.LatticeSignature
import SKEFTHawking.RokhlinClassification
import SKEFTHawking.RokhlinBridge
import SKEFTHawking.RokhlinHMRankFour
import SKEFTHawking.KitaevSixteenFold

namespace SKEFTHawking

/-- An even unimodular integer form together with the ASSUMPTION `2 ∣ σ/8`.

    This is lattice data only: a rank, a Gram matrix, a proof that the matrix is even unimodular, and
    the assumed divisibility `topo`. It contains no manifold, no smooth structure and no spin structure.
    The intersection form of a closed smooth spin 4-manifold gives an instance (even unimodular by Wu's
    formula and Poincaré duality, `topo` by Rokhlin's theorem), and that is the intended reading, but
    nothing in the record enforces it.

    `8 ∣ σ` is not a field: it is the theorem `eight_dvd_latticeSig`. Given it, `topo` is equivalent to
    `16 ∣ σ`. Its signature is `latticeSig form` (see `EvenUnimodularFormWithTwoDvd.sig`). -/
structure EvenUnimodularFormWithTwoDvd where
  /-- rank of the lattice. -/
  rank : ℕ
  /-- the Gram matrix of the form. -/
  form : Matrix (Fin rank) (Fin rank) ℤ
  /-- the form is even unimodular. -/
  even_unimod : IsEvenUnimodular form
  /-- ASSUMED: `2 ∣ σ/8`. Together with the proved `8 ∣ σ` this is equivalent to `16 ∣ σ`, the
      conclusion of Rokhlin's theorem, so it is the whole content of that theorem for this record. For
      a smooth spin 4-manifold it is the evenness of the Â-genus, equivalently the Guillou–Marin /
      Freedman–Kirby characteristic-surface congruence. It is NOT the lattice `Arf(redQuad)`, which
      vanishes identically on even unimodular forms (`RokhlinArfNoGo.lean`). -/
  topo : (2 : ℤ) ∣ latticeSig form / 8

/-- The signature of the record is the signature of its form. -/
noncomputable def EvenUnimodularFormWithTwoDvd.sig (M : EvenUnimodularFormWithTwoDvd) : ℤ :=
  latticeSig M.form

/-- `8 ∣ σ` for an even unimodular form (van der Blij). Unconditional: it does not use `topo`. -/
theorem EvenUnimodularFormWithTwoDvd.eight_dvd_sig (M : EvenUnimodularFormWithTwoDvd) : 8 ∣ M.sig :=
  eight_dvd_latticeSig M.rank M.form M.even_unimod

/-- `16 ∣ σ` for an even unimodular form with the assumed factor `topo : 2 ∣ σ/8`.

    This is the arithmetic step from the proved `8 ∣ σ` and the assumed `2 ∣ σ/8`. It is NOT Rokhlin's
    theorem: the assumption `topo` is equivalent to the conclusion, and the record contains no
    manifold. -/
theorem EvenUnimodularFormWithTwoDvd.sixteen_dvd_sig (M : EvenUnimodularFormWithTwoDvd) :
    16 ∣ M.sig :=
  sixteen_dvd_latticeSig M.form M.even_unimod M.topo

/-- The enumeration `sixteen_enumeration_of_rokhlin_hyp` with its third conjunct stated over
    `EvenUnimodularFormWithTwoDvd`. That conjunct, `16 ∣ σ`, follows from the record's assumed field
    `topo` (`EvenUnimodularFormWithTwoDvd.sixteen_dvd_sig`); no divisibility hypothesis appears in the
    signature of this theorem because the record carries it. So this is not an unconditional statement
    about 4-manifolds, and it does not show that the four occurrences of 16 have a common origin. -/
theorem sixteen_enumeration_given_two_dvd :
    (∑ f : SMFermion, components f) = 16 ∧
    (16 : ZMod 16) = 0 ∧
    (∀ M : EvenUnimodularFormWithTwoDvd, (16 : ℤ) ∣ M.sig) ∧
    (∀ ν : ℤ, Kitaev16.kitaevCentralCharge (ν + 16)
        = Kitaev16.kitaevCentralCharge ν + 8) :=
  ⟨total_components_with_nu_R, by decide,
   fun M => M.sixteen_dvd_sig, Kitaev16.kitaevCentralCharge_period16⟩

/-! ## Deprecated names

Kept only because manuscripts and the hypothesis registry still cite them. They assert nothing
beyond the declarations above. -/

/-- Deprecated name of `EvenUnimodularFormWithTwoDvd`. The record contains no manifold. -/
@[deprecated EvenUnimodularFormWithTwoDvd (since := "2026-12-27")]
abbrev SmoothSpinManifold4 := EvenUnimodularFormWithTwoDvd

/-- Deprecated name of `EvenUnimodularFormWithTwoDvd.sixteen_dvd_sig`. Not Rokhlin's theorem. -/
@[deprecated EvenUnimodularFormWithTwoDvd.sixteen_dvd_sig (since := "2026-12-27")]
theorem SmoothSpinManifold4.rokhlin (M : EvenUnimodularFormWithTwoDvd) : 16 ∣ M.sig :=
  M.sixteen_dvd_sig

/-- Deprecated name of `EvenUnimodularFormWithTwoDvd.eight_dvd_sig`. -/
@[deprecated EvenUnimodularFormWithTwoDvd.eight_dvd_sig (since := "2026-12-27")]
theorem SmoothSpinManifold4.eight_dvd_sig (M : EvenUnimodularFormWithTwoDvd) : 8 ∣ M.sig :=
  M.eight_dvd_sig

@[deprecated (since := "2026-12-27")]
alias sixteen_convergence_unconditional := sixteen_enumeration_given_two_dvd

end SKEFTHawking
