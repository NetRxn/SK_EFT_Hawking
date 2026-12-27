import SKEFTHawking.FiniteDephasingScheduleLindblad
import SKEFTHawking.FiniteDephasingGenerator

/-! The generator of the reset and dephasing flow, compared with the Lindblad generator of
reset and uniform block dephasing at a diagonal faithful state. For nonnegative rates the
dissipation operator `γ (A - E A) + η (A - D A)` on observables is minus the trace dual of
the Lindblad generator, which generates the state evolution `exp (t L)`. The generator on a
reconstructed space is this dissipation operator in coordinates. -/

noncomputable section
open Matrix
open scoped ComplexOrder

namespace SKEFTHawking.FiniteDephasingSchedule
open FinitePositiveKernel FiniteKMSGeometry
open OpenSystems DiagonalLindblad GibbsBlockRelaxation

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] (ell : κ → n → ℝ)
variable (w : n → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)

/-- For a diagonal faithful state and nonnegative rates the dissipation operator of reset
and block dephasing on observables is, paired by the trace, minus the Lindblad
generator. -/
theorem trace_dissipator_eq_neg_lindbladGenerator {γ η : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (A X : Matrix n n ℂ) :
    (((γ : ℂ) • (A - expectation (Root.ofWeights w hw hsum) A) +
        (η : ℂ) • (A - (diagonalBlockDephasing ell w hw hsum).D A)) * X).trace =
      -(A * lindbladGenerator 0 (jumps ell w γ η) X).trace := by
  rw [generator_state ell w (fun i => (hw i).le) hsum γ η hγ hη, expectation_apply,
    Root.ofWeights_rho]
  have hd := (diagonalBlockDephasing ell w hw hsum).pair.dual A X
  rw [diagonalBlockDephasing, blockDephasing_D] at hd
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.one_mul,
    smul_eq_mul]
  rw [diagonalBlockDephasing, hd]
  have hc : (diagonal (fun i => ((w i : ℝ) : ℂ)) * A).trace = (A * density w).trace := by
    rw [Matrix.trace_mul_comm]; rfl
  rw [hc]
  ring

variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℂ} {M : ι → Matrix n n ℂ}
variable (hK : K.PosSemidef) (hKM : K = (Root.ofWeights w hw hsum).formKernel M)
variable (hE : ∀ u, expectation (Root.ofWeights w hw hsum) (M u) ∈
  Submodule.span ℂ (Set.range M))
variable (hD : ∀ u, (diagonalBlockDephasing ell w hw hsum).D (M u) ∈
  Submodule.span ℂ (Set.range M))

/-- For a diagonal faithful state and nonnegative rates the generator on the reconstructed
space is, in coordinates and paired by the trace, minus the Lindblad generator of reset and
block dephasing. -/
theorem trace_generator_eq_neg_lindbladGenerator {γ η : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (z : Space K hK) (X : Matrix n n ℂ) :
    ((Root.ofWeights w hw hsum).coordinates hK hKM
        ((diagonalBlockDephasing ell w hw hsum).generator hK hKM hE hD γ η z) * X).trace =
      -((Root.ofWeights w hw hsum).coordinates hK hKM z *
        lindbladGenerator 0 (jumps ell w γ η) X).trace := by
  rw [Dephasing.coordinates_generator]
  exact trace_dissipator_eq_neg_lindbladGenerator ell w hw hsum hγ hη _ X

end SKEFTHawking.FiniteDephasingSchedule
