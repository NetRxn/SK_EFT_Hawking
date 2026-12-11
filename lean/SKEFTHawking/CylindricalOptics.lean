import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Stationary circular null optics: pointwise affine adapters for #258
Coordinate derivation and independent Christoffel/Israel residual checks are in scripts/research/cylinder_optics.py.
In 4D take -N²dt²+dr²+D²dz²+ℓ²(dφ+βdt)². Work at a regular open section N,D,ℓ>0,
outward, J=p_z=0,E>0, radial coordinate proper distance. θ is the log-area derivative
with respect to affine (not radial or harmonic) parameter. No regular axis, caustic,
Einstein equations, energy condition, or distributional identity is inferred by fiat.
-/

namespace SKEFTHawking.CylindricalOptics

/-- Differentiate the log of the area density along an outgoing null ray. -/
theorem logArea_affine {rOf D L : ℝ → ℝ} {x E N d l : ℝ}
    (hD0 : D (rOf x) ≠ 0) (hL0 : L (rOf x) ≠ 0)
    (hD : HasDerivAt D d (rOf x)) (hL : HasDerivAt L l (rOf x))
    (hRay : HasDerivAt rOf (E/N) x) :
    HasDerivAt (fun s => Real.log (D (rOf s) * L (rOf s)))
        ((E/N)*(d/D (rOf x)+l/L (rOf x))) x := by
  apply (((hD.mul hL).log (mul_ne_zero hD0 hL0)).comp x hRay).congr_deriv
  simp only [Pi.mul_apply]
  field_simp

/-- Change-of-parameter check: composing a radial primitive with dλ/dr=N/E
with an outgoing ray dr/dλ=E/N gives derivative one. -/
theorem affine_parameter_normalization {rOf aff : ℝ → ℝ} {x E N : ℝ}
    (hE : E ≠ 0) (hN : N ≠ 0)
    (hprimitive : HasDerivAt aff (N/E) (rOf x))
    (hRay : HasDerivAt rOf (E/N) x) :
    HasDerivAt (fun s => aff (rOf s)) 1 x := by
  apply (hprimitive.comp x hRay).congr_deriv
  field_simp

/-- Explicit Ricci contraction for the stationary metric in the companion coordinate calculation. -/
def opticalRicci (q a b c D₂D L₂L : ℝ) : ℝ :=
  q^2 * (a*(b+c)-D₂D-L₂L)

/-- Differentiate the screen expansion in affine parameter, with no field equation or
energy inequality assumed. The shear-square is ½q²(b-c)², and the geometric Ricci
term matches the independent Christoffel contraction. -/
theorem affine_expansion_derivative {rOf N D L Dr Lr : ℝ → ℝ} {x E n₂ d₂ l₂ : ℝ}
    (hN0 : N (rOf x) ≠ 0) (hD0 : D (rOf x) ≠ 0) (hL0 : L (rOf x) ≠ 0)
    (hN : HasDerivAt N n₂ (rOf x))
    (hD : HasDerivAt D (Dr (rOf x)) (rOf x)) (hL : HasDerivAt L (Lr (rOf x)) (rOf x))
    (hd : HasDerivAt Dr d₂ (rOf x)) (hl : HasDerivAt Lr l₂ (rOf x))
    (hRay : HasDerivAt rOf (E/N (rOf x)) x) :
    let u := rOf x
    let q := E/N u
    let b := Dr u/D u
    let c := Lr u/L u
    HasDerivAt (fun s => (E/N (rOf s))*(Dr (rOf s)/D (rOf s)+Lr (rOf s)/L (rOf s)))
      (-(q*(b+c))^2/2 - q^2*(b-c)^2/2 - opticalRicci q (n₂/N u) b c (d₂/D u) (l₂/L u)) x := by
  dsimp only
  have hq := (hasDerivAt_const (rOf x) E).div hN hN0
  have hraw := (hq.mul ((hd.div hD hD0).add (hl.div hL hL0))).comp x hRay
  apply hraw.congr_deriv
  unfold opticalRicci
  simp only [Pi.div_apply, Pi.add_apply]
  field_simp
  ring

/-- Two-screen inequality for an independently established Ricci-null-convergence condition.
This is local, independent of the `n−1` coefficient in a separate abstract 4D wrapper. -/
theorem focusing_from_nonneg_ricci {q b c R : ℝ} (hR : 0 ≤ R) :
    -(q*(b+c))^2/2-q^2*(b-c)^2/2-R ≤ -(q*(b+c))^2/2 := by
  have hnonnegative : 0 ≤ q^2*(b-c)^2 := by positivity
  linarith

/-- Israel jump, with outward normal on both sides and common lapse, energy and affine
normalization. σ is measured by the local circular observer orthogonal to the two screens.
The specific Israel energy identity is an explicit input, not a conclusion from surface NEC. -/
theorem israel_outgoing_jump {q bm cm bp cp κ σ : ℝ}
    (hI : κ*σ = -((bp+cp)-(bm+cm))) :
    q*(bp+cp)-q*(bm+cm) = -κ*q*σ := by linear_combination q*hI

theorem no_upward_jump {q bm cm bp cp κ σ : ℝ} (hq : 0 ≤ q) (hκ : 0 ≤ κ) (hσ : 0 ≤ σ)
    (hI : κ*σ = -((bp+cp)-(bm+cm))) :
    q*(bp+cp) ≤ q*(bm+cm) := by
  have hh := israel_outgoing_jump (q:=q) hI
  have hn : 0 ≤ κ*q*σ := mul_nonneg (mul_nonneg hκ hq) hσ
  linarith

/-- The simple negative-tension surface (σ,pφ,pz)=(-1,1,1) saturates intrinsic NEC
yet makes the outgoing optical jump positive for q=κ=1. -/
theorem surface_null_test_insufficient :
    let σ : ℝ := -1
    let p : ℝ := 1
    0 ≤ σ+p ∧ 0 < -1*1*σ := by norm_num

/-- The normal observer u has u·u=-1 and the two spacelike screen vectors unit norm.
Expressing the Israel postulate κS_uu=−([Kuu]+[tr K]) in this frame gives the
required σ identity without assumptions on the longitudinal pressures or off-diagonal flux. -/
theorem israel_energy_projection {κ σ Kuu δb δc : ℝ}
    (hIsrael : κ*σ = -(Kuu+(-Kuu+δb+δc))) :
    κ*σ = -(δb+δc) := by linarith

/-- For this crossing and q>0, the distributional null-energy coefficient q²σ
is nonnegative iff σ≥0. No division by a delta distribution is involved. -/
theorem crossing_NEC_iff {q σ : ℝ} (hq : 0 < q) :
    0 ≤ q^2*σ ↔ 0 ≤ σ := by
  exact mul_nonneg_iff_of_pos_left (sq_pos_of_pos hq)

/-- Pointwise stationary metric value (not a separate lab metric). -/
def gQuad (N D L β vt vr vp vz : ℝ) : ℝ :=
  -(N*vt)^2+vr^2+(L*(vp+β*vt))^2+(D*vz)^2

theorem zeroJ_zeroZ_null {N E β D L : ℝ} (hN : N ≠ 0) :
    gQuad N D L β (E/N^2) (E/N) (-β*E/N^2) 0 = 0 := by
  unfold gQuad
  field_simp; ring

#print axioms zeroJ_zeroZ_null
#print axioms israel_energy_projection
#print axioms crossing_NEC_iff
#print axioms logArea_affine
#print axioms affine_parameter_normalization
#print axioms affine_expansion_derivative
#print axioms focusing_from_nonneg_ricci
#print axioms israel_outgoing_jump
#print axioms no_upward_jump
#print axioms surface_null_test_insufficient
end SKEFTHawking.CylindricalOptics
