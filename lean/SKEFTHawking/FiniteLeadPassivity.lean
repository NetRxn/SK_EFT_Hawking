import SKEFTHawking.FiniteLeadScattering

/-!
# Passivity and observed transmission in a finite lead model

Nonnegative scalar absorption makes the channel flux deficit positive semidefinite.
The flux missing from the observed ports is twice the absorption coefficient times the Gram matrix of the response.
-/

namespace SKEFTHawking.NEGF

open Matrix
open scoped ComplexOrder

variable {D C : Type*}

/-- At a nonsingular energy, a nonnegative absorber makes the physical scattering matrix
contractive on the entire incoming channel space. -/
theorem leadScattering_deficit_posSemidef [Fintype D] [DecidableEq D] [Fintype C] [DecidableEq C]
    (H : Matrix D D ℂ) (hH : H.IsHermitian) (W : Matrix D C ℂ) (E η : ℝ)
    (hη : 0 ≤ η) (hinv : IsUnit (leadRetardedArg H W E η).det) :
    (1 - (leadScattering H W E η)ᴴ * leadScattering H W E η).PosSemidef := by
  rw [leadScattering_flux H hH W E η hinv]
  exact (posSemidef_conjTranspose_mul_self _).smul
    (mul_nonneg (by norm_num) (Complex.zero_le_real.mpr hη))

end SKEFTHawking.NEGF
