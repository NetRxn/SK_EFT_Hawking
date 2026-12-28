/-
# `16 ∣ σ` for the record `EvenUnimodularFormWithTwoDvd`, with `8 ∣ σ` taken from [HM]

`EvenUnimodularFormWithTwoDvd` (in `SpinRokhlinInterface`) carries an even unimodular form
(`even_unimod`) and the ASSUMED factor `topo : 2 ∣ σ/8`. This module derives `8 ∣ σ` from
`even_unimod` given the single global input [HM] (indefinite even unimodular ⟹ primitive isotropic
vector), with theta-modularity supplying the definite case (`eight_dvd_latticeSig_of_definite`,
`eight_dvd_latticeSig_of_HM`), and then combines it with `topo`.

`sixteen_dvd_sig_of_HM` and `sixteen_enumeration_given_two_dvd_of_HM` are therefore conditional on
BOTH [HM] and the record's field `topo`. Since `topo` is equivalent to `16 ∣ σ` once `8 ∣ σ` holds,
neither is Rokhlin's theorem, and the record contains no manifold. [HM] has since been proved
(`RokhlinHMRankFour`), which gives the versions without `hHM` in `SpinRokhlinInterface`.

Dependency graph: [Θ] = `eight_dvd_rank` (theta-modularity) and [HM] = Hilbert-symbol Hasse–Minkowski.
Kernel-pure, no new axioms.
-/

import Mathlib
import SKEFTHawking.SpinRokhlinInterface
import SKEFTHawking.RokhlinFromHM

namespace SKEFTHawking

/-- `16 ∣ σ` for the record, with `8 ∣ σ` derived from [HM] (`eight_dvd_latticeSig_of_HM`, definite case by
theta-modularity) and the factor of two taken from the record's ASSUMED field `topo`. Not Rokhlin's
theorem: `topo` is equivalent to the conclusion. -/
theorem EvenUnimodularFormWithTwoDvd.sixteen_dvd_sig_of_HM (hHM : HasIsotropicVectorHyp)
    (M : EvenUnimodularFormWithTwoDvd) :
    16 ∣ M.sig :=
  sixteen_dvd_latticeSig_of_HM_of_topo hHM M.form M.even_unimod M.topo

/-- The enumeration `sixteen_enumeration_given_two_dvd` with `8 ∣ σ` taken from [HM]. Its `16 ∣ σ`
conjunct rests on [HM] and on the record's assumed field `topo`. The fourth conjunct is the Kitaev
period, as in `sixteen_enumeration_of_rokhlin_hyp`. An enumeration, not a common-origin statement. -/
theorem sixteen_enumeration_given_two_dvd_of_HM (hHM : HasIsotropicVectorHyp) :
    (∑ f : SMFermion, components f) = 16 ∧
    (16 : ZMod 16) = 0 ∧
    (∀ M : EvenUnimodularFormWithTwoDvd, (16 : ℤ) ∣ M.sig) ∧
    (∀ ν : ℤ, Kitaev16.kitaevCentralCharge (ν + 16)
        = Kitaev16.kitaevCentralCharge ν + 8) :=
  ⟨total_components_with_nu_R, by decide,
   fun M => M.sixteen_dvd_sig_of_HM hHM, Kitaev16.kitaevCentralCharge_period16⟩

end SKEFTHawking
