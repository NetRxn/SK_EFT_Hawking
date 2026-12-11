import SKEFTHawking.OpticalFocusing
import SKEFTHawking.CylindricalOptics
open SKEFTHawking.OpticalFocusing SKEFTHawking.CylindricalOptics Set

namespace SKEFTHawking.CylindricalOptics
/-- Conditional end-to-end limit on the outgoing smooth regular interval for the specific
metric data, assuming coordinate optical-Ricci nonnegativity along that null ray. Requires
neither a chosen expansion derivative nor a separately postulated scalar Raychaudhuri law. -/
theorem smooth_cylinder_affine_limit {a b E : ℝ}
    {r N D L Nr Dr Lr Drr Lrr : ℝ → ℝ} (hab : a ≤ b)
    (hE : 0 < E)
    (hdata : ∀ x ∈ Icc a b, let u := r x
      0 < N u ∧ 0 < D u ∧ 0 < L u ∧
      HasDerivAt N (Nr u) u ∧ HasDerivAt D (Dr u) u ∧ HasDerivAt L (Lr u) u ∧
      HasDerivAt Dr (Drr u) u ∧ HasDerivAt Lr (Lrr u) u ∧ HasDerivAt r (E/N u) x ∧
      0 ≤ opticalRicci (E/N u) (Nr u/N u) (Dr u/D u) (Lr u/L u) (Drr u/D u) (Lrr u/L u))
    (hcut : Dr (r a)/D (r a) + Lr (r a)/L (r a) < 0) :
    b-a < -2 / ((E/N (r a))*(Dr (r a)/D (r a) + Lr (r a)/L (r a))) := by
  let θ := fun s => (E/N (r s))*(Dr (r s)/D (r s) + Lr (r s)/L (r s))
  let derivθ := fun s =>
    let u := r s;
    let q := E/N u;
    let b' := Dr u/D u;
    let c' := Lr u/L u;
    -(q*(b'+c'))^2/2 - q^2*(b'-c')^2/2 - opticalRicci q (Nr u/N u) b' c' (Drr u/D u) (Lrr u/L u)
  apply two_screen_max_affine_length (θ:=θ) (d:=derivθ) hab
  · exact mul_neg_of_pos_of_neg (div_pos hE (hdata a ⟨le_rfl,hab⟩).1) hcut
  · intro x hx
    obtain ⟨hN,hD,hL,hN',hD',hL',hd,hl,hr,_⟩ := hdata x hx
    exact affine_expansion_derivative hN.ne' hD.ne' hL.ne' hN' hD' hL' hd hl hr
  · intro x hx
    obtain ⟨_,_,_,_,_,_,_,_,_,hR⟩ := hdata x hx
    dsimp only [derivθ,θ]
    linarith [focusing_from_nonneg_ricci (q:=E/N (r x)) (b:=Dr (r x)/D (r x)) (c:=Lr (r x)/L (r x)) hR]
#print axioms smooth_cylinder_affine_limit
end SKEFTHawking.CylindricalOptics
