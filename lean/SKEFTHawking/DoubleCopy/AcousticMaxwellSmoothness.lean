import SKEFTHawking.DoubleCopy.AcousticMaxwell
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Smoothness for the acoustic Maxwell obstruction

Local `C²` regularity of the complex amplitude supplies the coordinate
derivatives and the commuting radial/axial mixed partials required by the
open-patch obstruction.
-/

namespace SKEFTHawking.DoubleCopy.AcousticMaxwell

open Filter
open scoped ContDiff Topology

/-- The radial slice derivative evaluates the Fréchet derivative on `(1, 0)`. -/
theorem radial_slice_fderiv (F : ℝ × ℝ → ℂ) (r z : ℝ)
    (h : DifferentiableAt ℝ F (r, z)) :
    deriv (fun x => F (x, z)) r = fderiv ℝ F (r, z) (1, 0) := by
  have hs : HasDerivAt (fun x : ℝ => (x, z)) (1, 0) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r z)
  exact (h.hasFDerivAt.comp_hasDerivAt r hs).deriv

/-- The axial slice derivative evaluates the Fréchet derivative on `(0, 1)`. -/
theorem axial_slice_fderiv (F : ℝ × ℝ → ℂ) (r z : ℝ)
    (h : DifferentiableAt ℝ F (r, z)) :
    deriv (fun x => F (r, x)) z = fderiv ℝ F (r, z) (0, 1) := by
  have hs : HasDerivAt (fun x : ℝ => (r, x)) (0, 1) z :=
    (hasDerivAt_const z r).prodMk (hasDerivAt_id z)
  exact (h.hasFDerivAt.comp_hasDerivAt z hs).deriv

/-- Local `C²` regularity gives a common value for the two radial/axial
mixed partials. -/
theorem commuting_slice_derivatives (F : ℝ × ℝ → ℂ) (r z : ℝ)
    (h : ContDiffAt ℝ 2 F (r, z)) :
    ∃ q : ℂ, HasDerivAt (fun w => deriv (fun x => F (x, w)) r) q z ∧
      HasDerivAt (fun x => deriv (fun w => F (x, w)) z) q r := by
  have hD : DifferentiableAt ℝ (fderiv ℝ F) (r, z) :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hComm : IsSymmSndFDerivAt ℝ F (r, z) := h.isSymmSndFDerivAt (by simp)
  let q := fderiv ℝ (fderiv ℝ F) (r, z) (0, 1) (1, 0)
  have hNear := h.eventually (by simp)
  have hr : Continuous (fun x : ℝ => (x, z)) := continuous_id.prodMk continuous_const
  have hz : Continuous (fun w : ℝ => (r, w)) := continuous_const.prodMk continuous_id
  have hrNear : ∀ᶠ x in 𝓝 r, ContDiffAt ℝ 2 F (x, z) :=
    hr.continuousAt hNear
  have hzNear : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 F (r, w) :=
    hz.continuousAt hNear
  have hEvalR := hD.hasFDerivAt.clm_apply (hasFDerivAt_const ((1, 0) : ℝ × ℝ) (r, z))
  have hEvalZ := hD.hasFDerivAt.clm_apply (hasFDerivAt_const ((0, 1) : ℝ × ℝ) (r, z))
  have hrJ : HasDerivAt (fun x : ℝ => (x, z)) (1, 0) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r z)
  have hzJ : HasDerivAt (fun w : ℝ => (r, w)) (0, 1) z :=
    (hasDerivAt_const z r).prodMk (hasDerivAt_id z)
  have hRZ : HasDerivAt (fun w => fderiv ℝ F (r, w) (1, 0)) q z := by
    simpa [Function.comp_def, q] using hEvalR.comp_hasDerivAt z hzJ
  have hZR : HasDerivAt (fun x => fderiv ℝ F (x, z) (0, 1)) q r := by
    simpa [Function.comp_def, q, hComm.eq (1, 0) (0, 1)] using hEvalZ.comp_hasDerivAt r hrJ
  refine ⟨q, hRZ.congr_of_eventuallyEq ?_, hZR.congr_of_eventuallyEq ?_⟩
  · filter_upwards [hzNear] with w hw
    exact radial_slice_fderiv F r w (hw.differentiableAt (by norm_num))
  · filter_upwards [hrNear] with x hx
    exact axial_slice_fderiv F x z (hx.differentiableAt (by norm_num))

/-- A locally `C²` amplitude of a closed aligned form vanishes throughout an
open chart patch with positive radius and nonzero circulation. -/
theorem rotating_eq_zero_on_open_of_contDiffAt
    (c A B : ℝ) (f : Amplitude) (U : Set (ℝ × ℝ × ℝ × ℝ))
    (hc : 0 < c) (hB : B ≠ 0) (hU : IsOpen U)
    (hSmooth : ∀ p ∈ U,
      ContDiffAt ℝ 2 (fun v : ℝ × ℝ × ℝ × ℝ => f v.1 v.2.1 v.2.2.1 v.2.2.2) p)
    (hClosed : ∀ {t r θ z : ℝ}, (t, r, θ, z) ∈ U →
      0 < r ∧ ClosedAt c A B f t r θ z) :
    ∀ {t r θ z : ℝ}, (t, r, θ, z) ∈ U → f t r θ z = 0 := by
  refine rotating_eq_zero_on_open c A B f U hc hB hU ?_ ?_
  · intro t r θ z hp
    have h := (hSmooth (t, r, θ, z) hp).differentiableAt (by norm_num)
    have hTime : DifferentiableAt ℝ (fun x : ℝ => (x, r, θ, z)) t :=
      differentiableAt_id.prodMk (differentiableAt_const (r, θ, z))
    have hRadial : DifferentiableAt ℝ (fun x : ℝ => (t, x, θ, z)) r :=
      (differentiableAt_const t).prodMk (differentiableAt_id.prodMk (differentiableAt_const (θ, z)))
    have hAngular : DifferentiableAt ℝ (fun x : ℝ => (t, r, x, z)) θ :=
      (differentiableAt_const t).prodMk
        ((differentiableAt_const r).prodMk (differentiableAt_id.prodMk (differentiableAt_const z)))
    have hAxial : DifferentiableAt ℝ (fun x : ℝ => (t, r, θ, x)) z :=
      (differentiableAt_const t).prodMk
        ((differentiableAt_const r).prodMk ((differentiableAt_const θ).prodMk differentiableAt_id))
    refine ⟨(hClosed hp).1, ⟨?_, ?_, ?_, ?_⟩, (hClosed hp).2⟩
    · simpa only [Function.comp_def] using h.comp t hTime
    · simpa only [Function.comp_def] using h.comp r hRadial
    · simpa only [Function.comp_def] using h.comp θ hAngular
    · simpa only [Function.comp_def] using h.comp z hAxial
  · intro t r θ z hp
    have hEmbed : ContDiff ℝ 2 (fun p : ℝ × ℝ => (t, p.1, θ, p.2)) :=
      contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    have h : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => f t p.1 θ p.2) (r, z) := by
      simpa only [Function.comp_def] using (hSmooth (t, r, θ, z) hp).comp (r, z) hEmbed.contDiffAt
    exact commuting_slice_derivatives (fun p => f t p.1 θ p.2) r z h

end SKEFTHawking.DoubleCopy.AcousticMaxwell
