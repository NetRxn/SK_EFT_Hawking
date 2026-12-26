import SKEFTHawking.NEGFGreenFunction

/-!
# Flux balance for a finite device coupled to leads

The columns of `W` couple incoming channels to a finite Hermitian device. The lead width
is `WWᴴ`, and the scalar absorber adds `iη` to the retarded argument. Multiplying the
difference of the argument and its adjoint by the channel response gives the flux balance.
-/

namespace SKEFTHawking.NEGF

open Matrix

variable {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]

/-- Retarded device argument with lead width `WWᴴ` and scalar absorber `η`. -/
noncomputable def leadRetardedArg (H : Matrix m m ℂ) (W : Matrix m c ℂ) (E η : ℝ) :
    Matrix m m ℂ :=
  retardedArg H E η + (Complex.I / 2) • (W * Wᴴ)

/-- The finite lead-coupled retarded Green matrix. When the argument is singular, Lean's matrix
inverse is `0`, so this is a Green matrix only under a nonsingularity hypothesis. -/
noncomputable def leadRetardedGreen (H : Matrix m m ℂ) (W : Matrix m c ℂ) (E η : ℝ) :
    Matrix m m ℂ :=
  (leadRetardedArg H W E η)⁻¹

/-- Channel scattering matrix for the finite device. -/
noncomputable def leadScattering (H : Matrix m m ℂ) (W : Matrix m c ℂ) (E η : ℝ) :
    Matrix c c ℂ :=
  1 - Complex.I • (Wᴴ * (leadRetardedGreen H W E η * W))

omit [Fintype m] [DecidableEq c] in
private theorem lead_width (H : Matrix m m ℂ) (hH : H.IsHermitian) (W : Matrix m c ℂ)
    (E η : ℝ) :
    Complex.I • ((leadRetardedArg H W E η)ᴴ - leadRetardedArg H W E η) =
      W * Wᴴ + (2 * (η : ℂ)) • (1 : Matrix m m ℂ) := by
  unfold leadRetardedArg retardedArg
  simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_one, hH.eq, Complex.star_def, map_add,
    map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq]

private theorem scattering_expansion (Z : Matrix c c ℂ) :
    1 - (1 - Complex.I • Z)ᴴ * (1 - Complex.I • Z) =
      Complex.I • (Z - Zᴴ) - Zᴴ * Z := by
  simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, Complex.star_def,
    Complex.conj_I, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul]
  match_scalars <;> ring_nf
  simp [Complex.I_sq]

/-- The missing channel flux equals the Gram matrix of the absorber response, weighted by
`2η`. The determinant hypothesis certifies the inverse used by the Green matrix. -/
theorem leadScattering_flux (H : Matrix m m ℂ) (hH : H.IsHermitian) (W : Matrix m c ℂ)
    (E η : ℝ) (hinv : IsUnit (leadRetardedArg H W E η).det) :
    1 - (leadScattering H W E η)ᴴ * leadScattering H W E η =
      (2 * (η : ℂ)) • ((leadRetardedGreen H W E η * W)ᴴ * (leadRetardedGreen H W E η * W)) := by
  let A := leadRetardedArg H W E η
  let X := leadRetardedGreen H W E η * W
  have hAX : A * X = W := by
    change A * (A⁻¹ * W) = W
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hinv, Matrix.one_mul]
  have hdiff : Wᴴ * X - (Wᴴ * X)ᴴ = Xᴴ * (Aᴴ - A) * X := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← conjTranspose_mul, hAX, Matrix.mul_assoc,
      hAX, conjTranspose_mul, conjTranspose_conjTranspose]
  change 1 - (1 - Complex.I • (Wᴴ * X))ᴴ * (1 - Complex.I • (Wᴴ * X)) =
    (2 * (η : ℂ)) • (Xᴴ * X)
  rw [scattering_expansion, hdiff, ← Matrix.smul_mul, ← Matrix.mul_smul,
    lead_width H hH W E η]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  abel

/-- With zero absorption and a nonsingular retarded argument the scattering matrix is unitary. -/
theorem leadScattering_unitary (H : Matrix m m ℂ) (hH : H.IsHermitian) (W : Matrix m c ℂ)
    (E : ℝ) (hinv : IsUnit (leadRetardedArg H W E 0).det) :
    leadScattering H W E 0 ∈ Matrix.unitaryGroup c ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.2
  have h := leadScattering_flux H hH W E 0 hinv
  simp only [Complex.ofReal_zero, mul_zero, zero_smul, sub_eq_zero] at h
  exact h.symm

end SKEFTHawking.NEGF
