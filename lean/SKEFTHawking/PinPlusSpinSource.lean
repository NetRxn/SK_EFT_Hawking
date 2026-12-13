import SKEFTHawking.PinPlusKTSpinPresentationRow
import SKEFTHawking.PinPlusGenuineCarrierIso
import SKEFTHawking.PinPlusKTKerPhiDoubles

/-!
# The empty-surface source cannot carry the K3 signature

The obstruction occurs before passing to the image of the forgetful map.
Reversal fixes every structure on this particular source. Its bordism group
therefore has exponent dividing two, and every additive integer signature
vanishes. The full characteristic-pair carrier has different reversal data.
No conclusion about an independently oriented spin source follows.
-/

open scoped Manifold
namespace SKEFTHawking.PinPlusSpinSource
open PinPlusCharPairData PinPlusKTKernelSector PinPlusKTSpinForgetPhi
open PinPlusKTSpinPresentationRow TangentialDataBordism BordismTheory
open PinPlusGenuineCarrierIso PinPlusCharPairBorTethered

variable {k : WithTop ℕ∞} (prov : CharPairWProviderPerOp (𝓡 4) k)

/-- The empty characteristic surface forces rank zero already on the source. -/
theorem reversal_fixed {s : SingularManifold PUnit k (𝓡 4)}
    (σ : (spinEmptyData prov).Mfd s) : (spinEmptyData prov).revStr σ = σ := by
  apply Subtype.ext
  exact revStr_fixed_of_rank_zero σ.val (spinSector_of_isEmpty_surf prov ⟨s, σ.val⟩ σ.prop)

/-- Every double is zero, including before applying the forgetful map. -/
theorem double_zero (x : DataBordismGrp (spinEmptyData prov)) : x + x = 0 :=
  dataBordism_two_torsion_of_revStr_trivial (spinEmptyData prov) (reversal_fixed prov) x

/-- No integer-valued additive invariant can detect any element of this source. -/
theorem integer_signature_zero (f : DataBordismGrp (spinEmptyData prov) →+ ℤ)
    (x : DataBordismGrp (spinEmptyData prov)) : f x = 0 := by
  have h := congrArg f (double_zero prov x)
  rw [map_add, map_zero] at h
  omega

/-- The K3 form condition would force the impossible value −16. -/
theorem no_presentation : IsEmpty (SpinPresentationRow prov) := by
  constructor
  intro row
  have h := row.hg
  rw [integer_signature_zero] at h
  norm_num at h

open PinPlusKTKerPhiDoubles

/-- On this source, the doubles condition requires injectivity. -/
theorem ker_iff_injective : KerPhiSubDoubles prov ↔ Function.Injective (spinForgetPhi prov) := by
  constructor
  · intro h x y he
    obtain ⟨z, hz⟩ := h (x - y) (by rw [map_sub, he, sub_self])
    exact sub_eq_zero.mp (hz.trans (double_zero prov z))
  · intro h x hx
    exact ⟨0, (h (hx.trans (map_zero _).symm)).trans (zero_add _).symm⟩

end SKEFTHawking.PinPlusSpinSource
