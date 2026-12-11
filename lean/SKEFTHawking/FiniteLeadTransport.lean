import SKEFTHawking.FiniteLeadScattering
import SKEFTHawking.FiniteLeadCaroli
import SKEFTHawking.FiniteLeadChannelBounds
import SKEFTHawking.NEGFTransportCertificate

/-!
# Transmission and conductance for a complete finite two-lead model

The columns of `WL` and `WR` couple the two leads to the same Hermitian device.
At a nonsingular energy and zero scalar absorption, the right-to-left Caroli trace
is bounded by both channel counts. The eigenvalues of the transmitted Gram matrix
supply the probabilities in the existing conductance certificate.
-/

namespace SKEFTHawking.NEGF

open Matrix

variable {D L R : Type*} [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]
  [Fintype R] [DecidableEq R]

/-- The lossless finite-device Caroli trace, with outgoing lead first, is at most the
smaller lead dimension. The inverse is certified at the chosen real energy. -/
theorem finiteLead_transmission_le_min_card (H : Matrix D D ℂ) (hH : H.IsHermitian)
    (WL : Matrix D L ℂ) (WR : Matrix D R ℂ) (E : ℝ)
    (hinv : IsUnit (leadRetardedArg H (fromCols WL WR) E 0).det) :
    (transmission (WL * WLᴴ) (WR * WRᴴ) (leadRetardedGreen H (fromCols WL WR) E 0)).re ≤
      min (Fintype.card L : ℝ) (Fintype.card R : ℝ) := by
  let W := fromCols WL WR
  have hS := Matrix.mem_unitaryGroup_iff'.mp (leadScattering_unitary H hH W E hinv)
  rw [← trace_leadScattering_rightToLeft_gram WL WR]
  exact rightLead_trace_le_min_card (leadScattering H W E 0) hS

/-- Scattering eigenchannels of a finite device satisfy the conductance certificate
with the unit upper bound derived from the lossless model. -/
theorem finiteLead_channelConductance_le_quantum {n : ℕ} (H : Matrix D D ℂ) (hH : H.IsHermitian)
    (WL : Matrix D L ℂ) (WR : Matrix D (Fin n) ℂ) (E G₀ : ℝ) (hG₀ : 0 ≤ G₀)
    (hinv : IsUnit (leadRetardedArg H (fromCols WL WR) E 0).det) :
    let S := leadScattering H (fromCols WL WR) E 0
    channelConductance G₀ (isHermitian_conjTranspose_mul_self S.toBlocks₁₂).eigenvalues ≤
      n * G₀ := by
  let S := leadScattering H (fromCols WL WR) E 0
  have hS := Matrix.mem_unitaryGroup_iff'.mp (leadScattering_unitary H hH _ E hinv)
  exact channelConductance_le_quantum G₀ hG₀ _ fun i =>
    (rightLead_transmission_eigenvalue_mem_Icc S hS i).2

end SKEFTHawking.NEGF
