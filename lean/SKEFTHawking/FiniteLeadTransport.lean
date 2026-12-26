import SKEFTHawking.FiniteLeadInvertibility
import SKEFTHawking.FiniteLeadPassivity
import SKEFTHawking.FiniteLeadCaroli
import SKEFTHawking.FiniteLeadChannelBounds
import SKEFTHawking.NEGFTransportCertificate

/-!
# Transmission and conductance bounds for a finite two-lead model

The columns of `WL` and `WR` couple the two leads to the same Hermitian device.
At a nonsingular energy and zero scalar absorption, the right-to-left Caroli trace
is bounded by both channel counts. The eigenvalues of the transmitted Gram matrix lie in
the unit interval, sum to the Caroli trace, and satisfy the existing conductance certificate
with `n` the number of incoming right channels. With positive scalar absorption each
eigenvalue still lies in the unit interval.
-/

namespace SKEFTHawking.NEGF

open Matrix

variable {D L R : Type*} [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]
  [Fintype R] [DecidableEq R]

/-- The lossless finite-device Caroli trace, with outgoing lead first, is at most the
smaller lead dimension. The hypothesis `hinv` makes the Green matrix a true inverse at the
chosen real energy. -/
theorem finiteLead_transmission_le_min_card (H : Matrix D D ℂ) (hH : H.IsHermitian)
    (WL : Matrix D L ℂ) (WR : Matrix D R ℂ) (E : ℝ)
    (hinv : IsUnit (leadRetardedArg H (fromCols WL WR) E 0).det) :
    (transmission (WL * WLᴴ) (WR * WRᴴ) (leadRetardedGreen H (fromCols WL WR) E 0)).re ≤
      min (Fintype.card L : ℝ) (Fintype.card R : ℝ) := by
  let W := fromCols WL WR
  have hS := Matrix.mem_unitaryGroup_iff'.mp (leadScattering_unitary H hH W E hinv)
  rw [← trace_leadScattering_rightToLeft_gram WL WR]
  exact rightLead_trace_le_min_card (leadScattering H W E 0) hS

/-- The eigenchannel conductance is `G₀` times the Caroli transmission with the outgoing lead
first. The identity is algebraic: it holds for any matrix `H` and any real `η`. At a singular
argument Lean's inverse is `0` and both sides vanish. -/
theorem finiteLead_channelConductance_eq_transmission {n : ℕ} (H : Matrix D D ℂ)
    (WL : Matrix D L ℂ) (WR : Matrix D (Fin n) ℂ) (E η G₀ : ℝ) :
    let W := fromCols WL WR
    let S := leadScattering H W E η
    channelConductance G₀ (isHermitian_conjTranspose_mul_self S.toBlocks₁₂).eigenvalues =
      G₀ * transmissionReal (WL * WLᴴ) (WR * WRᴴ) (leadRetardedGreen H W E η) := by
  intro W S
  have hsum := (isHermitian_conjTranspose_mul_self S.toBlocks₁₂).trace_eq_sum_eigenvalues
  have htr : (S.toBlocks₁₂ᴴ * S.toBlocks₁₂).trace =
      transmission (WL * WLᴴ) (WR * WRᴴ) (leadRetardedGreen H W E η) :=
    trace_leadScattering_rightToLeft_gram WL WR _
  rw [channelConductance, transmissionReal, ← htr, hsum]
  simp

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

/-- The lossless Caroli trace bound applies at every energy without a dark eigenstate. -/
theorem finiteLead_transmission_le_min_card_of_no_dark (H : Matrix D D ℂ) (hH : H.IsHermitian)
    (WL : Matrix D L ℂ) (WR : Matrix D R ℂ) (E : ℝ)
    (h : ¬ ∃ v ≠ 0, H *ᵥ v = (E : ℂ) • v ∧ (fromCols WL WR)ᴴ *ᵥ v = 0) :
    (transmission (WL * WLᴴ) (WR * WRᴴ) (leadRetardedGreen H (fromCols WL WR) E 0)).re ≤
      min (Fintype.card L : ℝ) (Fintype.card R : ℝ) :=
  finiteLead_transmission_le_min_card H hH WL WR E
    (isUnit_iff_ne_zero.mpr (fun hz ↦ h ((leadRetardedArg_det_eq_zero_iff_dark H hH _ E).mp hz)))

/-- Each observed right-to-left transmission eigenvalue remains in the unit interval under
positive scalar absorption, including at dark eigenenergies of the lossless device. -/
theorem finiteLead_eigenvalue_mem_Icc_of_pos (H : Matrix D D ℂ) (hH : H.IsHermitian)
    (W : Matrix D (L ⊕ R) ℂ) (E η : ℝ) (hη : 0 < η) (i : R) :
    (isHermitian_conjTranspose_mul_self (leadScattering H W E η).toBlocks₁₂).eigenvalues i
      ∈ Set.Icc (0 : ℝ) 1 :=
  rightLead_transmission_eigenvalue_mem_Icc_of_contraction _ (leadScattering_deficit_posSemidef
    H hH W E η hη.le (leadRetardedArg_det_isUnit_of_pos H hH W E η hη)) i

end SKEFTHawking.NEGF
