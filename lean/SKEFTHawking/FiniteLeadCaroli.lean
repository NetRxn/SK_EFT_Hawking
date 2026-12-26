import Mathlib.Data.Matrix.ColumnRowPartitioned
import SKEFTHawking.LandauerConductance

/-!
# Directed finite-channel Caroli transmission

For a coupling with columns partitioned into left and right channels, the upper-right
block of the scattering matrix maps incoming right channels to outgoing left channels.
Its Gram trace gives the Caroli transmission with the outgoing lead as the first argument.
-/

namespace SKEFTHawking.NEGF

open Matrix

variable {D L R : Type*} [Fintype D] [DecidableEq L] [DecidableEq R]

/-- For any matrix `G`, the scattering block from right to left is `-i WLᴴ G WR`. -/
theorem leadScattering_rightToLeft (WL : Matrix D L ℂ) (WR : Matrix D R ℂ)
    (G : Matrix D D ℂ) :
    let W := fromCols WL WR
    (1 - Complex.I • (Wᴴ * (G * W))).toBlocks₁₂ = (-Complex.I) • (WLᴴ * (G * WR)) := by
  dsimp only
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, mul_fromCols, fromRows_mul_fromCols]
  ext l r
  simp [toBlocks₁₂]

/-- For any matrix `G`, summing the transmitted powers over all incoming right channels gives
the complex Caroli trace for the left and right lead broadenings, in that order. -/
theorem trace_leadScattering_rightToLeft_gram [Fintype L] [Fintype R]
    (WL : Matrix D L ℂ) (WR : Matrix D R ℂ) (G : Matrix D D ℂ) :
    let W := fromCols WL WR
    let t := (1 - Complex.I • (Wᴴ * (G * W))).toBlocks₁₂
    (tᴴ * t).trace = transmission (WL * WLᴴ) (WR * WRᴴ) G := by
  dsimp only
  rw [leadScattering_rightToLeft WL WR G]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp [transmission]
  rw [Matrix.mul_assoc (WRᴴ * Gᴴ) WL, Matrix.trace_mul_comm (WRᴴ * Gᴴ)]
  simp only [Matrix.mul_assoc]

end SKEFTHawking.NEGF
