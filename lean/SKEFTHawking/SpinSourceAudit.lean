import SKEFTHawking.PinPlusSpinSource
import SKEFTHawking.PinPlusKTSpinSigmaStock

/-!
# The K3 supplier on the empty-surface source

The obstruction applies to a basis and fundamental class belonging to the
same total atom bundle, before any extra package data are considered.
It does not assert that the atom bundle is empty or exclude K3 geometry
on a separately oriented source.
-/

open scoped Manifold
namespace SKEFTHawking.SpinSourceAudit
open SingularCohomologyInt SpinSigmaRoute TangentialDataBordism PinPlusKTSpinForgetPhi
open PinPlusCharPairBorTethered PinPlusKTSpinSigmaAtom PinPlusKTSpinSigmaStock PinPlusSpinSource
variable {k : WithTop ℕ∞} {prov : CharPairWProviderPerOp (𝓡 4) k}

/-- Divisibility is automatic for this source. -/
theorem automatic_dvd (a : SpinSigmaAtoms prov) : ∀ x, (16 : ℤ) ∣ a.sig x := by
  intro x
  rw [integer_signature_zero prov]
  exact dvd_zero _

/-- The rank and Gram requirements already contradict the atom signature. -/
theorem no_k3_gram (a : SpinSigmaAtoms prov) (g : StrMfd (spinEmptyData prov))
    (hrank : (a.B g).rank = 22) :
    ¬ IntCongr (Matrix.reindex (finCongr hrank) (finCongr hrank)
      (interMatrix (a.fc g) (a.B g))) k3Form := by
  intro hk3
  exact (no_presentation prov).false (spinPresentationRow_of_atoms a (automatic_dvd a) g hrank hk3)

/-- A realizing element on this data is impossible, without a divisibility hypothesis. -/
theorem no_k3 (a : SpinSigmaAtoms prov) : IsEmpty (K3RealizingElement a) :=
  ⟨fun g ↦ no_k3_gram a g.g g.hrank g.hk3⟩

end SKEFTHawking.SpinSourceAudit
