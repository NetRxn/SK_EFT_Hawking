import SKEFTHawking.TopologicalBand.SphereAreaTransgression
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import SKEFTHawking.TopologicalBand.BlochProjectorPhase
import Mathlib.Analysis.SpecialFunctions.Sqrt
import SKEFTHawking.TopologicalBand.SphericalTriangleArea
import SKEFTHawking.TopologicalBand.SphereAreaCellCharts

/-!
# Area transport for an admitted sphere-valued triangle

A smooth sphere map and the affine-normalized triangle interpolate within a
common open hemisphere. The signed area change is the flux through the
three directed edge homotopies. Applying the pair of charts to a rectangle
cancels the diagonal and leaves only its four outer edges.
-/

namespace SKEFTHawking.TopologicalBand
open Filter Matrix SKEFTHawking.Topological
open scoped Topology

noncomputable section

private abbrev Chart3 := ℝ × ℝ × ℝ
private abbrev Vector3 := Fin 3 → ℝ

private def timeDir : Chart3 := (1, 0, 0)
private def firstDir : Chart3 := (0, 1, 0)
private def secondDir : Chart3 := (0, 0, 1)

private theorem coordinate_deriv {f : ℝ → Vector3} {v : Vector3} {x : ℝ}
    (h : HasDerivAt f v x) (i : Fin 3) :
    HasDerivAt (fun x => f x i) (v i) x :=
  (ContinuousLinearMap.proj i : Vector3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt x h

private theorem tangent_of_near_unit {f : ℝ → Vector3} {v : Vector3} {x : ℝ}
    (h : HasDerivAt f v x) (hunit : ∀ᶠ y in 𝓝 x, dNormSq (f y) = 1) :
    f x ⬝ᵥ v = 0 := by
  have hnorm : HasDerivAt (fun y => dNormSq (f y)) (2 * (f x ⬝ᵥ v)) x := by
    have hsum := (((coordinate_deriv h 0).pow 2).add ((coordinate_deriv h 1).pow 2)).add
      ((coordinate_deriv h 2).pow 2)
    refine hsum.congr_deriv ?_
    simp [dotProduct, Fin.sum_univ_three]
    ring
  have hzero := (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hunit
  have heq := hnorm.unique hzero
  linarith only [heq]

private theorem mixed_deriv_on_line {f : Chart3 → Vector3} {p e v : Chart3}
    {g : ℝ → Chart3} {s : ℝ} (hg : HasDerivAt g v s) (hgp : g s = p)
    (hf : ContDiffAt ℝ 2 f p) :
    HasDerivAt (fun r => fderiv ℝ f (g r) e) (fderiv ℝ (fderiv ℝ f) p v e) s := by
  subst p
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hline := hD.hasFDerivAt.comp_hasDerivAt s hg
  exact (ContinuousLinearMap.apply ℝ Vector3 e).hasFDerivAt.comp_hasDerivAt s hline

/-- The local sphere transgression follows from ordinary `C²` regularity of
a map to the unit sphere in a neighborhood. -/
theorem sphereArea_deriv_transgression_of_contDiffAt
    {f : Chart3 → Vector3} {t x y : ℝ}
    (hf : ContDiffAt ℝ 2 f (t,x,y))
    (hu : ∀ᶠ p in 𝓝 (t,x,y), dNormSq (f p) = 1) :
    deriv (fun s => sphereAreaDensity (f (s,x,y))
      (fderiv ℝ f (s,x,y) firstDir) (fderiv ℝ f (s,x,y) secondDir)) t =
    deriv (fun s => sphereAreaDensity (f (t,s,y))
      (fderiv ℝ f (t,s,y) timeDir) (fderiv ℝ f (t,s,y) secondDir)) x -
    deriv (fun s => sphereAreaDensity (f (t,x,s))
      (fderiv ℝ f (t,x,s) timeDir) (fderiv ℝ f (t,x,s) firstDir)) y := by
  let p : Chart3 := (t,x,y)
  have htLine : HasDerivAt (fun s : ℝ => (s,x,y)) timeDir t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t (x,y))
  have hxLine : HasDerivAt (fun s : ℝ => (t,s,y)) firstDir x :=
    (hasDerivAt_const x t).prodMk ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  have hyLine : HasDerivAt (fun s : ℝ => (t,x,s)) secondDir y :=
    (hasDerivAt_const y t).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
  have hDf := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have ht := hDf.comp_hasDerivAt t htLine
  have hx := hDf.comp_hasDerivAt x hxLine
  have hy := hDf.comp_hasDerivAt y hyLine
  have htUnit := htLine.continuousAt.tendsto.eventually hu
  have hxUnit := hxLine.continuousAt.tendsto.eventually hu
  have hyUnit := hyLine.continuousAt.tendsto.eventually hu
  have hTanT := tangent_of_near_unit ht htUnit
  have hTanX := tangent_of_near_unit hx hxUnit
  have hTanY := tangent_of_near_unit hy hyUnit
  have hs := hf.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)
  let D := fderiv ℝ (fderiv ℝ f) p
  have htx := mixed_deriv_on_line htLine rfl (e := firstDir) hf
  have hxt := (mixed_deriv_on_line hxLine rfl (e := timeDir) hf).congr_deriv (hs _ _)
  have hty := mixed_deriv_on_line htLine rfl (e := secondDir) hf
  have hyt := (mixed_deriv_on_line hyLine rfl (e := timeDir) hf).congr_deriv (hs _ _)
  have hxy := mixed_deriv_on_line hxLine rfl (e := secondDir) hf
  have hyx := (mixed_deriv_on_line hyLine rfl (e := firstDir) hf).congr_deriv (hs _ _)
  exact sphereArea_deriv_transgression
    (fun t x y => f (t,x,y))
    (fun t x y => fderiv ℝ f (t,x,y) timeDir)
    (fun t x y => fderiv ℝ f (t,x,y) firstDir)
    (fun t x y => fderiv ℝ f (t,x,y) secondDir)
    t x y (D timeDir firstDir) (D timeDir secondDir) (D firstDir secondDir)
    hu.self_of_nhds hTanT hTanX hTanY
    (coordinate_deriv ht) (coordinate_deriv hx) (coordinate_deriv hy)
    (coordinate_deriv htx) (coordinate_deriv hxt) (coordinate_deriv hty)
    (coordinate_deriv hyt) (coordinate_deriv hxy) (coordinate_deriv hyx)


end

end SKEFTHawking.TopologicalBand

namespace SKEFTHawking.TopologicalBand
open MeasureTheory Set

private def restrictToInterval (a b x : ℝ) : ℝ := max a (min b x)

private theorem restrictToInterval_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    restrictToInterval a b x ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private theorem restrictToInterval_eq {a b x : ℝ} (h : x ∈ Set.Icc a b) :
    restrictToInterval a b x = x := by
  unfold restrictToInterval
  rw [min_eq_right h.2, max_eq_right h.1]

private theorem continuous_restrictToInterval (a b : ℝ) :
    Continuous (restrictToInterval a b) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The rectangle homotopy formula only needs continuity of the differentiated
fluxes on the closed patch. The primitives need their stated derivatives there. -/
theorem integral_rectangle_change_of_continuousOn_flux {s t a b c d : ℝ}
    (hst : s ≤ t) (hab : a ≤ b) (hcd : c ≤ d)
    (area F G FX GY : ℝ → ℝ → ℝ → ℝ)
    (hFX : ContinuousOn (fun p : ℝ × ℝ × ℝ => FX p.1 p.2.1 p.2.2)
      (Icc s t ×ˢ Icc a b ×ˢ Icc c d))
    (hGY : ContinuousOn (fun p : ℝ × ℝ × ℝ => GY p.1 p.2.1 p.2.2)
      (Icc s t ×ˢ Icc a b ×ˢ Icc c d))
    (hdt : ∀ τ ∈ Icc s t, ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      HasDerivAt (fun u => area u x y) (FX τ x y - GY τ x y) τ)
    (hx : ∀ τ ∈ Icc s t, ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      HasDerivAt (fun u => F τ u y) (FX τ x y) x)
    (hy : ∀ τ ∈ Icc s t, ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      HasDerivAt (G τ x) (GY τ x y) y) :
    (∫ y in c..d, ∫ x in a..b, area t x y - area s x y) =
      ∫ τ in s..t,
        ((∫ y in c..d, F τ b y - F τ a y) - ∫ x in a..b, G τ x d - G τ x c) := by
  let proj : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun z =>
    (restrictToInterval s t z.1, restrictToInterval a b z.2.1, restrictToInterval c d z.2.2)
  have hproj : Continuous proj :=
    ((continuous_restrictToInterval s t).comp continuous_fst).prodMk
      (((continuous_restrictToInterval a b).comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_restrictToInterval c d).comp (continuous_snd.comp continuous_snd)))
  have hmem (z : ℝ × ℝ × ℝ) : proj z ∈ Icc s t ×ˢ Icc a b ×ˢ Icc c d :=
    ⟨restrictToInterval_mem hst _, restrictToInterval_mem hab _, restrictToInterval_mem hcd _⟩
  refine integral_rectangle_change_eq_boundary_flux hst hab hcd area F G
    (fun τ x y => FX (restrictToInterval s t τ) (restrictToInterval a b x) (restrictToInterval c d y))
    (fun τ x y => GY (restrictToInterval s t τ) (restrictToInterval a b x) (restrictToInterval c d y))
    (hFX.comp_continuous hproj hmem) (hGY.comp_continuous hproj hmem) ?_ ?_ ?_
  · intro τ hτ x hx' y hy'
    simpa only [restrictToInterval_eq hτ, restrictToInterval_eq hx', restrictToInterval_eq hy']
      using hdt τ hτ x hx' y hy'
  · intro τ hτ x hx' y hy'
    simpa only [restrictToInterval_eq hτ, restrictToInterval_eq hx', restrictToInterval_eq hy']
      using hx τ hτ x hx' y hy'
  · intro τ hτ x hx' y hy'
    simpa only [restrictToInterval_eq hτ, restrictToInterval_eq hx', restrictToInterval_eq hy']
      using hy τ hτ x hx' y hy'


end SKEFTHawking.TopologicalBand

namespace SKEFTHawking.TopologicalBand
open Filter Matrix MeasureTheory Set SKEFTHawking.Topological
open scoped Topology
noncomputable section

private def sphereDensityInDirections (f : Chart3 → Vector3) (v w : Chart3) (p : Chart3) : ℝ :=
  sphereAreaDensity (f p) (fderiv ℝ f p v) (fderiv ℝ f p w)

private theorem contDiffAt_sphereDensity
    {f : Chart3 → Vector3} {p : Chart3} (hf : ContDiffAt ℝ 2 f p) (v w : Chart3) :
    ContDiffAt ℝ 1 (sphereDensityInDirections f v w) p := by
  have h0 : ContDiffAt ℝ 1 f p := hf.of_le one_le_two
  have hD := hf.fderiv_right (m := 1) (by norm_num)
  have hv : ContDiffAt ℝ 1 (fun q => fderiv ℝ f q v) p :=
    hD.clm_apply contDiffAt_const
  have hw : ContDiffAt ℝ 1 (fun q => fderiv ℝ f q w) p :=
    hD.clm_apply contDiffAt_const
  unfold sphereDensityInDirections
  simp only [sphereAreaDensity, dotProduct, cross_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  fun_prop

private theorem continuousAt_sphereDensity_directionDerivative
    {f : Chart3 → Vector3} {p : Chart3} (hf : ContDiffAt ℝ 2 f p) (v w e : Chart3) :
    ContinuousAt (fun q => fderiv ℝ (sphereDensityInDirections f v w) q e) p :=
  (ContinuousLinearMap.apply ℝ ℝ e).continuous.continuousAt.comp
    ((contDiffAt_sphereDensity hf v w).continuousAt_fderiv one_ne_zero)

private theorem chartTime (t x y : ℝ) : HasDerivAt (fun s : ℝ => (s,x,y)) timeDir t :=
  (hasDerivAt_id' t).prodMk (hasDerivAt_const t (x,y))

private theorem chartFirst (t x y : ℝ) : HasDerivAt (fun s : ℝ => (t,s,y)) firstDir x :=
  (hasDerivAt_const x t).prodMk ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))

private theorem chartSecond (t x y : ℝ) : HasDerivAt (fun s : ℝ => (t,x,s)) secondDir y :=
  (hasDerivAt_const y t).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))

/-- A sphere-valued C² map on a neighborhood of each closed patch point
changes its oriented area by its signed edge flux. -/
theorem integral_smooth_spherePatch_change
    {s t a b c d : ℝ} (hst : s ≤ t) (hab : a ≤ b) (hcd : c ≤ d)
    (f : Chart3 → Vector3)
    (hs : ∀ p ∈ Icc s t ×ˢ Icc a b ×ˢ Icc c d, ContDiffAt ℝ 2 f p)
    (hu : ∀ p ∈ Icc s t ×ˢ Icc a b ×ˢ Icc c d, ∀ᶠ q in 𝓝 p, dNormSq (f q) = 1) :
    (∫ y in c..d, ∫ x in a..b,
      sphereDensityInDirections f firstDir secondDir (t,x,y) -
      sphereDensityInDirections f firstDir secondDir (s,x,y)) =
    ∫ τ in s..t,
      ((∫ y in c..d, sphereDensityInDirections f timeDir secondDir (τ,b,y) -
        sphereDensityInDirections f timeDir secondDir (τ,a,y)) -
      ∫ x in a..b, sphereDensityInDirections f timeDir firstDir (τ,x,d) -
        sphereDensityInDirections f timeDir firstDir (τ,x,c)) := by
  let A := sphereDensityInDirections f firstDir secondDir
  let F := sphereDensityInDirections f timeDir secondDir
  let G := sphereDensityInDirections f timeDir firstDir
  have hx (τ x y : ℝ) (h : (τ,x,y) ∈ Icc s t ×ˢ Icc a b ×ˢ Icc c d) :
      HasDerivAt (fun u => F (τ,u,y)) (fderiv ℝ F (τ,x,y) firstDir) x := by
    exact (contDiffAt_sphereDensity (hs _ h) timeDir secondDir).differentiableAt_one.hasFDerivAt
      |>.comp_hasDerivAt x (chartFirst τ x y)
  have hy (τ x y : ℝ) (h : (τ,x,y) ∈ Icc s t ×ˢ Icc a b ×ˢ Icc c d) :
      HasDerivAt (fun u => G (τ,x,u)) (fderiv ℝ G (τ,x,y) secondDir) y := by
    exact (contDiffAt_sphereDensity (hs _ h) timeDir firstDir).differentiableAt_one.hasFDerivAt
      |>.comp_hasDerivAt y (chartSecond τ x y)
  refine integral_rectangle_change_of_continuousOn_flux hst hab hcd
    (fun τ x y => A (τ,x,y)) (fun τ x y => F (τ,x,y)) (fun τ x y => G (τ,x,y))
    (fun τ x y => fderiv ℝ F (τ,x,y) firstDir)
    (fun τ x y => fderiv ℝ G (τ,x,y) secondDir) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact ContinuousAt.continuousWithinAt
      (continuousAt_sphereDensity_directionDerivative (hs p hp) timeDir secondDir firstDir)
  · intro p hp
    exact ContinuousAt.continuousWithinAt
      (continuousAt_sphereDensity_directionDerivative (hs p hp) timeDir firstDir secondDir)
  · intro τ hτ x hx' y hy'
    have h : (τ,x,y) ∈ Icc s t ×ˢ Icc a b ×ˢ Icc c d := ⟨hτ,hx',hy'⟩
    have hA := (contDiffAt_sphereDensity (hs _ h) firstDir secondDir).differentiableAt_one
    have hder := hA.hasFDerivAt.comp_hasDerivAt τ (chartTime τ x y)
    simp only [Function.comp_def] at hder
    have he := sphereArea_deriv_transgression_of_contDiffAt (hs _ h) (hu _ h)
    change deriv (fun r => A (r,x,y)) τ =
      deriv (fun r => F (τ,r,y)) x - deriv (fun r => G (τ,x,r)) y at he
    rw [hder.deriv, (hx τ x y h).deriv, (hy τ x y h).deriv] at he
    exact hder.congr_deriv he
  · intro τ hτ x hx' y hy'
    exact hx τ x y ⟨hτ,hx',hy'⟩
  · intro τ hτ x hx' y hy'
    exact hy τ x y ⟨hτ,hx',hy'⟩

end
end SKEFTHawking.TopologicalBand

namespace SKEFTHawking.TopologicalBand
open Filter Matrix MeasureTheory Set SKEFTHawking.Topological
open scoped Topology
noncomputable section

/-- Area flux through the path traced by one directed edge during the homotopy. -/
def sphereHomotopyEdgeDensity (e : ℝ → ℝ → Vector3) (t x : ℝ) : ℝ :=
  sphereAreaDensity (e t x) (deriv (fun s => e s x) t) (deriv (e t) x)

theorem sphereDensityInDirections_first_edge {f : Chart3 → Vector3} {t x y : ℝ}
    (h : DifferentiableAt ℝ f (t,x,y)) :
    sphereDensityInDirections f timeDir firstDir (t,x,y) =
      sphereHomotopyEdgeDensity (fun s r => f (s,r,y)) t x := by
  have ht := (h.hasFDerivAt.comp_hasDerivAt t (chartTime t x y)).deriv
  have hx := (h.hasFDerivAt.comp_hasDerivAt x (chartFirst t x y)).deriv
  simp only [Function.comp_def] at ht hx
  simp only [sphereDensityInDirections, sphereHomotopyEdgeDensity, ht, hx]

theorem sphereDensityInDirections_second_edge {f : Chart3 → Vector3} {t x y : ℝ}
    (h : DifferentiableAt ℝ f (t,x,y)) :
    sphereDensityInDirections f timeDir secondDir (t,x,y) =
      sphereHomotopyEdgeDensity (fun s r => f (s,x,r)) t y := by
  have ht := (h.hasFDerivAt.comp_hasDerivAt t (chartTime t x y)).deriv
  have hy := (h.hasFDerivAt.comp_hasDerivAt y (chartSecond t x y)).deriv
  simp only [Function.comp_def] at ht hy
  simp only [sphereDensityInDirections, sphereHomotopyEdgeDensity, ht, hy]

theorem sphereHomotopyEdgeDensity_collapsed (e : ℝ → Vector3) (t x : ℝ) :
    sphereHomotopyEdgeDensity (fun t _ => e t) t x = 0 := by
  simp [sphereHomotopyEdgeDensity, sphereAreaDensity, cross_apply, dotProduct, Fin.sum_univ_three]

/-- The flux through a collapsed edge vanishes. The three remaining traces
are the directed edges of the Duffy-parametrized triangle. -/
theorem integral_smooth_sphereTriangle_change
    (f : Chart3 → Vector3)
    (hs : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f p)
    (hu : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ᶠ q in 𝓝 p, dNormSq (f q) = 1)
    (ab bc ac : ℝ → ℝ → Vector3) (corner : ℝ → Vector3)
    (hAB : ∀ τ x, f (τ,x,0) = ab τ x) (hBC : ∀ τ y, f (τ,1,y) = bc τ y)
    (hAC : ∀ τ x, f (τ,x,1) = ac τ x) (hCorner : ∀ τ y, f (τ,0,y) = corner τ) :
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      sphereDensityInDirections f firstDir secondDir (1,x,y) -
      sphereDensityInDirections f firstDir secondDir (0,x,y)) =
      ∫ τ in (0 : ℝ)..1,
        ((∫ y in (0 : ℝ)..1, sphereHomotopyEdgeDensity bc τ y) -
        ∫ x in (0 : ℝ)..1, sphereHomotopyEdgeDensity ac τ x -
          sphereHomotopyEdgeDensity ab τ x) := by
  rw [integral_smooth_spherePatch_change zero_le_one zero_le_one zero_le_one f hs hu]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro τ hτ
  dsimp only
  apply congrArg₂ (fun a b : ℝ => a - b)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro y hy
    dsimp only
    have hright := sphereDensityInDirections_second_edge
      ((hs (τ,1,y) ⟨hτ,⟨zero_le_one,le_rfl⟩,hy⟩).differentiableAt (by norm_num))
    have hleft := sphereDensityInDirections_second_edge
      ((hs (τ,0,y) ⟨hτ,⟨le_rfl,zero_le_one⟩,hy⟩).differentiableAt (by norm_num))
    have hr : (fun t r => f (t,1,r)) = bc := funext fun t => funext (hBC t)
    have hl : (fun t r => f (t,0,r)) = fun t _ => corner t := funext fun t => funext (hCorner t)
    rw [hr] at hright
    rw [hl, sphereHomotopyEdgeDensity_collapsed] at hleft
    rw [hright, hleft, sub_zero]
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    dsimp only
    have htop := sphereDensityInDirections_first_edge
      ((hs (τ,x,1) ⟨hτ,hx,⟨zero_le_one,le_rfl⟩⟩).differentiableAt (by norm_num))
    have hbottom := sphereDensityInDirections_first_edge
      ((hs (τ,x,0) ⟨hτ,hx,⟨le_rfl,zero_le_one⟩⟩).differentiableAt (by norm_num))
    have ht : (fun t r => f (t,r,1)) = ac := funext fun t => funext (hAC t)
    have hb : (fun t r => f (t,r,0)) = ab := funext fun t => funext (hAB t)
    rw [ht] at htop
    rw [hb] at hbottom
    rw [htop, hbottom]

end
end SKEFTHawking.TopologicalBand

namespace SKEFTHawking.TopologicalBand

open Matrix SKEFTHawking.Topological

noncomputable section

/-- Positive radial normalization in Euclidean coordinates. -/
def sphereNormalize (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (dNormSq v))⁻¹ • v

private theorem sphereNormalize_eq_neg_occupied (v : Fin 3 → ℝ) :
    sphereNormalize v = -occupiedBlochVector v := by
  ext i
  simp [sphereNormalize, occupiedBlochVector, Pi.smul_apply, smul_eq_mul]

theorem dNormSq_sphereNormalize {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    dNormSq (sphereNormalize v) = 1 := by
  rw [sphereNormalize_eq_neg_occupied]
  simpa [dNormSq, Pi.neg_apply] using dNormSq_occupiedBlochVector hv

theorem sphereNormalize_eq_of_unit {v : Fin 3 → ℝ} (hv : dNormSq v = 1) :
    sphereNormalize v = v := by simp [sphereNormalize, hv]

theorem contDiffAt_sphereNormalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Fin 3 → ℝ} {p : E} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f p) (hp : f p ≠ 0) :
    ContDiffAt ℝ n (fun x => sphereNormalize (f x)) p := by
  have hcoord := contDiffAt_pi.mp hf
  have hs : ContDiffAt ℝ n (fun x => dNormSq (f x)) p :=
    (((hcoord 0).pow 2).add ((hcoord 1).pow 2)).add ((hcoord 2).pow 2)
  have hnorm := blochPauli_gap_pos (f p) hp
  have hroot := hs.sqrt (Real.sqrt_pos.mp hnorm).ne'
  exact (hroot.inv hnorm.ne').smul hf

private def sphereMix (a b : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ := a + t • (b - a)

/-- Interpolate inside the positive half-space before normalizing the result. -/
def sphereHemisphereHomotopy (a b : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  sphereNormalize (sphereMix a b t)

private theorem sphereMix_axis_pos {u a b : Fin 3 → ℝ} {t : ℝ}
    (ha : 0 < u ⬝ᵥ a) (hb : 0 < u ⬝ᵥ b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < u ⬝ᵥ sphereMix a b t := by
  have hEq : u ⬝ᵥ sphereMix a b t = (1 - t) * (u ⬝ᵥ a) + t * (u ⬝ᵥ b) := by
    simp [sphereMix, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hEq]
  rcases eq_or_lt_of_le ht.1 with hzero | hpos
  · simpa [← hzero] using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos hpos hb)

theorem sphereHemisphereHomotopy_unit {u a b : Fin 3 → ℝ} {t : ℝ}
    (ha : 0 < u ⬝ᵥ a) (hb : 0 < u ⬝ᵥ b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dNormSq (sphereHemisphereHomotopy a b t) = 1 := by
  apply dNormSq_sphereNormalize
  have h := sphereMix_axis_pos ha hb ht
  intro h0
  simp [h0] at h

theorem contDiffAt_sphereHemisphereHomotopy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → Fin 3 → ℝ} {p : E} {n : WithTop ℕ∞} {t : ℝ} {u : Fin 3 → ℝ}
    (hA : ContDiffAt ℝ n a p) (hB : ContDiffAt ℝ n b p)
    (ha : 0 < u ⬝ᵥ a p) (hb : 0 < u ⬝ᵥ b p) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContDiffAt ℝ n (fun z : ℝ × E => sphereHemisphereHomotopy (a z.2) (b z.2) z.1) (t,p) := by
  have hLiftA := hA.comp (t,p) contDiff_snd.contDiffAt
  have hLiftB := hB.comp (t,p) contDiff_snd.contDiffAt
  have hMix : ContDiffAt ℝ n (fun z : ℝ × E => sphereMix (a z.2) (b z.2) z.1) (t,p) :=
    hLiftA.add (contDiff_fst.contDiffAt.smul (hLiftB.sub hLiftA))
  apply contDiffAt_sphereNormalize hMix
  have h := sphereMix_axis_pos ha hb ht
  change sphereMix (a p) (b p) t ≠ 0
  intro h0
  simp [h0] at h

theorem sphereHemisphereHomotopy_zero {a b : Fin 3 → ℝ} (ha : dNormSq a = 1) :
    sphereHemisphereHomotopy a b 0 = a := by
  simp [sphereHemisphereHomotopy, sphereMix, sphereNormalize_eq_of_unit ha]

theorem sphereHemisphereHomotopy_one (a b : Fin 3 → ℝ) :
    sphereHemisphereHomotopy a b 1 = sphereNormalize b := by
  simp [sphereHemisphereHomotopy, sphereMix]


end

end SKEFTHawking.TopologicalBand

namespace SKEFTHawking.TopologicalBand
open Filter Matrix Set SKEFTHawking.Topological
open scoped Topology
noncomputable section

private abbrev Plane := ℝ × ℝ
private abbrev Space := Fin 3 → ℝ
private def segment {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) (t : ℝ) :=
  a + t • (b-a)
private def duffy {E : Type*} [AddCommGroup E] [Module ℝ E] (a b c : E)
    (s t : ℝ) := segment a (segment b c t) s

private theorem segment_axis_pos {u a b : Space} {t : ℝ}
    (ha : 0 < u ⬝ᵥ a) (hb : 0 < u ⬝ᵥ b) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < u ⬝ᵥ segment a b t :=
  sphereMix_axis_pos ha hb ht

private theorem segment_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) :
    segment a b 0 = a := by simp [segment]

private theorem segment_one {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) :
    segment a b 1 = b := by simp [segment]

/-- Interpolate the smooth field and the unnormalized affine triangle in the
one common open hemisphere, then project to the sphere. -/
def triangleHemisphereHomotopy (f : Plane → Space) (p q r : Plane)
    (a b c : Space) (z : ℝ × ℝ × ℝ) : Space :=
  sphereHemisphereHomotopy (f (duffy p q r z.2.1 z.2.2)) (duffy a b c z.2.1 z.2.2) z.1

/-- Shared edge interpolation depends only on the endpoints and the pullback
of the original smooth field along that directed edge. -/
def hemisphereEdgeHomotopy (f : Plane → Space) (p q : Plane) (a b : Space)
    (τ t : ℝ) : Space :=
  sphereHemisphereHomotopy (f (segment p q t)) (segment a b t) τ

theorem triangleHemisphereHomotopy_edgeAB (f : Plane → Space) (p q r : Plane)
    (a b c : Space) (τ s : ℝ) :
    triangleHemisphereHomotopy f p q r a b c (τ,s,0) =
      hemisphereEdgeHomotopy f p q a b τ s := by
  simp [triangleHemisphereHomotopy, hemisphereEdgeHomotopy, duffy, segment_zero]

theorem triangleHemisphereHomotopy_edgeBC (f : Plane → Space) (p q r : Plane)
    (a b c : Space) (τ t : ℝ) :
    triangleHemisphereHomotopy f p q r a b c (τ,1,t) =
      hemisphereEdgeHomotopy f q r b c τ t := by
  simp [triangleHemisphereHomotopy, hemisphereEdgeHomotopy, duffy, segment_one]

theorem triangleHemisphereHomotopy_edgeAC (f : Plane → Space) (p q r : Plane)
    (a b c : Space) (τ s : ℝ) :
    triangleHemisphereHomotopy f p q r a b c (τ,s,1) =
      hemisphereEdgeHomotopy f p r a c τ s := by
  simp [triangleHemisphereHomotopy, hemisphereEdgeHomotopy, duffy, segment_one]

theorem triangleHemisphereHomotopy_collapsed (f : Plane → Space) (p q r : Plane)
    (a b c : Space) (τ t : ℝ) :
    triangleHemisphereHomotopy f p q r a b c (τ,0,t) =
      sphereHemisphereHomotopy (f p) a τ := by
  simp [triangleHemisphereHomotopy, duffy, segment_zero]

theorem triangleHemisphereHomotopy_start {f : Plane → Space} {p q r : Plane} {s t : ℝ}
    (h : dNormSq (f (duffy p q r s t)) = 1) (a b c : Space) :
    triangleHemisphereHomotopy f p q r a b c (0,s,t) = f (duffy p q r s t) :=
  sphereHemisphereHomotopy_zero h

theorem triangleHemisphereHomotopy_finish (f : Plane → Space) (p q r : Plane)
    (a b c : Space) (s t : ℝ) :
    triangleHemisphereHomotopy f p q r a b c (1,s,t) = normalizedAffineTriangle a b c s t := by
  unfold triangleHemisphereHomotopy
  rw [sphereHemisphereHomotopy_one]
  ext i
  change (Real.sqrt (dNormSq (duffy a b c s t)))⁻¹ * duffy a b c s t i =
    duffy a b c s t i / Real.sqrt (dNormSq (duffy a b c s t))
  rw [div_eq_mul_inv, mul_comm]

private theorem contDiff_duffy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c : E) : ContDiff ℝ 2 (fun z : Plane => duffy a b c z.1 z.2) := by
  unfold duffy segment
  fun_prop

set_option maxHeartbeats 1000000 in
theorem triangleHemisphereHomotopy_regular
    {f : Plane → Space} {p q r : Plane} {u a b c : Space} {τ s t : ℝ}
    (hf : ContDiffAt ℝ 2 f (duffy p q r s t))
    (hField : 0 < u ⬝ᵥ f (duffy p q r s t))
    (ha : 0 < u ⬝ᵥ a) (hb : 0 < u ⬝ᵥ b) (hc : 0 < u ⬝ᵥ c)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ 2 (triangleHemisphereHomotopy f p q r a b c) (τ,s,t) ∧
      ∀ᶠ z in 𝓝 (τ,s,t), dNormSq (triangleHemisphereHomotopy f p q r a b c z) = 1 := by
  let A : Plane → Space := fun z => f (duffy p q r z.1 z.2)
  let B : Plane → Space := fun z => duffy a b c z.1 z.2
  have hF : ContDiffAt ℝ (2 : WithTop ℕ∞) A (s,t) :=
    hf.comp (s,t) (contDiff_duffy p q r).contDiffAt
  have hB : ContDiffAt ℝ (2 : WithTop ℕ∞) B (s,t) :=
    (contDiff_duffy a b c).contDiffAt
  have hpA : 0 < u ⬝ᵥ A (s,t) := hField
  have hpB : 0 < u ⬝ᵥ B (s,t) := segment_axis_pos ha (segment_axis_pos hb hc ht) hs
  have hSmooth := contDiffAt_sphereHemisphereHomotopy (E := Plane)
    (a := A) (b := B) (p := (s,t)) (n := 2) (t := τ) (u := u) hF hB hpA hpB hτ
  change ContDiffAt ℝ 2
    (fun z : ℝ × Plane => sphereHemisphereHomotopy (A z.2) (B z.2) z.1) (τ,s,t) ∧ _
  refine ⟨hSmooth, ?_⟩
  let mixed : ℝ × Plane → Space := fun z => sphereMix (A z.2) (B z.2) z.1
  have hproj : ContinuousAt (Prod.snd : ℝ × Plane → Plane) (τ,s,t) :=
    continuous_snd.continuousAt
  have hLiftA : ContinuousAt (fun z : ℝ × Plane => A z.2) (τ,s,t) :=
    hF.continuousAt.comp (f := (Prod.snd : ℝ × Plane → Plane)) (x := (τ,s,t)) hproj
  have hLiftB : ContinuousAt (fun z : ℝ × Plane => B z.2) (τ,s,t) :=
    hB.continuousAt.comp (f := (Prod.snd : ℝ × Plane → Plane)) (x := (τ,s,t)) hproj
  have ht0 : ContinuousAt (Prod.fst : ℝ × Plane → ℝ) (τ,s,t) := continuous_fst.continuousAt
  have hmix : ContinuousAt mixed (τ,s,t) :=
    hLiftA.add (ht0.smul (hLiftB.sub hLiftA))
  have hPositive : 0 < u ⬝ᵥ mixed (τ,s,t) := sphereMix_axis_pos hpA hpB hτ
  have hMix : mixed (τ,s,t) ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hPositive
    exact (lt_irrefl 0) hPositive
  have hne : ∀ᶠ z : ℝ × Plane in 𝓝 (τ,s,t), mixed z ≠ 0 :=
    ContinuousAt.eventually_ne hmix hMix
  change ∀ᶠ z : ℝ × Plane in 𝓝 (τ,s,t), dNormSq (sphereNormalize (mixed z)) = 1
  exact hne.mono fun _ hz => dNormSq_sphereNormalize hz

end
end SKEFTHawking.TopologicalBand

namespace SKEFTHawking.TopologicalBand
open Filter Matrix MeasureTheory Set SKEFTHawking.Topological
open scoped Topology
noncomputable section

private def unitChart : Set Chart3 :=
  Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

private def sphereParametricDensity (n : ℝ → ℝ → Vector3) (s t : ℝ) : ℝ :=
  sphereAreaDensity (n s t)
    (fun i => deriv (fun q => n q t i) s) (fun i => deriv (fun q => n s q i) t)

private theorem sphereSpatialDensity_eq_parametric {f : Chart3 → Vector3} {τ s t : ℝ}
    (h : DifferentiableAt ℝ f (τ,s,t)) :
    sphereDensityInDirections f firstDir secondDir (τ,s,t) =
      sphereParametricDensity (fun u v => f (τ,u,v)) s t := by
  have hs := h.hasFDerivAt.comp_hasDerivAt s (chartFirst τ s t)
  have ht := h.hasFDerivAt.comp_hasDerivAt t (chartSecond τ s t)
  have hd₁ : fderiv ℝ f (τ,s,t) firstDir = fun i => deriv (fun u => f (τ,u,t) i) s := by
    funext i
    simpa only [Function.comp_def] using (coordinate_deriv hs i).deriv.symm
  have hd₂ : fderiv ℝ f (τ,s,t) secondDir = fun i => deriv (fun v => f (τ,s,v) i) t := by
    funext i
    simpa only [Function.comp_def] using (coordinate_deriv ht i).deriv.symm
  simp only [sphereDensityInDirections, sphereParametricDensity, hd₁, hd₂]

private theorem actual_triangle_flux_regularity
    {f : Plane → Vector3} {p q r : Plane} {axis a b c : Vector3}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (duffy p q r s t))
    (hPos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 < axis ⬝ᵥ f (duffy p q r s t))
    (ha : 0 < axis ⬝ᵥ a) (hb : 0 < axis ⬝ᵥ b) (hc : 0 < axis ⬝ᵥ c)
    (z : Chart3) (hz : z ∈ unitChart) :
    ContDiffAt ℝ 2 (triangleHemisphereHomotopy f p q r a b c) z ∧
      ∀ᶠ z' in 𝓝 z, dNormSq (triangleHemisphereHomotopy f p q r a b c z') = 1 := by
  rcases z with ⟨τ,s,t⟩
  exact triangleHemisphereHomotopy_regular
    (hf s hz.2.1 t hz.2.2) (hPos s hz.2.1 t hz.2.2) ha hb hc hz.1 hz.2.1 hz.2.2

/-- The physical pullback and its normalized affine interpolant differ in
integrated density by the signed flux of their three common-hemisphere edge
homotopies. -/
theorem admitted_sphere_triangle_change
    (f : Plane → Vector3) (p q r : Plane) (axis a b c : Vector3)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (duffy p q r s t))
    (hPos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 < axis ⬝ᵥ f (duffy p q r s t))
    (hUnit : ∀ z, dNormSq (f z) = 1)
    (ha : 0 < axis ⬝ᵥ a) (hb : 0 < axis ⬝ᵥ b) (hc : 0 < axis ⬝ᵥ c) :
    (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
      sphereParametricDensity (normalizedAffineTriangle a b c) s t -
      sphereParametricDensity (fun x y => f (duffy p q r x y)) s t) =
      ∫ τ in (0 : ℝ)..1,
        ((∫ y in (0 : ℝ)..1, sphereHomotopyEdgeDensity (hemisphereEdgeHomotopy f q r b c) τ y) -
        ∫ x in (0 : ℝ)..1, sphereHomotopyEdgeDensity (hemisphereEdgeHomotopy f p r a c) τ x -
          sphereHomotopyEdgeDensity (hemisphereEdgeHomotopy f p q a b) τ x) := by
  let H := triangleHemisphereHomotopy f p q r a b c
  have hReg (z : Chart3) (hz : z ∈ unitChart) :=
    actual_triangle_flux_regularity hf hPos ha hb hc z hz
  let AB := hemisphereEdgeHomotopy f p q a b
  let BC := hemisphereEdgeHomotopy f q r b c
  let AC := hemisphereEdgeHomotopy f p r a c
  have hFlux := integral_smooth_sphereTriangle_change H
    (fun z hz => (hReg z hz).1) (fun z hz => (hReg z hz).2)
    AB BC AC (fun τ => sphereHemisphereHomotopy (f p) a τ)
    (triangleHemisphereHomotopy_edgeAB f p q r a b c)
    (triangleHemisphereHomotopy_edgeBC f p q r a b c)
    (triangleHemisphereHomotopy_edgeAC f p q r a b c)
    (triangleHemisphereHomotopy_collapsed f p q r a b c)
  rw [← hFlux]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro s hs
  have h1 := ((hReg (1,s,t) ⟨⟨zero_le_one,le_rfl⟩,hs,ht⟩).1).differentiableAt (by norm_num)
  have h0 := ((hReg (0,s,t) ⟨⟨le_rfl,zero_le_one⟩,hs,ht⟩).1).differentiableAt (by norm_num)
  have he₁ : (fun s t => H (1,s,t)) = normalizedAffineTriangle a b c := by
    funext s t
    exact triangleHemisphereHomotopy_finish f p q r a b c s t
  have he₀ : (fun s t => H (0,s,t)) = fun s t => f (duffy p q r s t) := by
    funext s t
    exact triangleHemisphereHomotopy_start (hUnit _) a b c
  dsimp only
  rw [sphereSpatialDensity_eq_parametric h1, sphereSpatialDensity_eq_parametric h0, he₁, he₀]

end
end SKEFTHawking.TopologicalBand

namespace SKEFTHawking.TopologicalBand
open Function MeasureTheory Set

private def unitSquare : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

private theorem intervalIntegrable_unitSquare_inner {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry unitSquare) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun x => f x y) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact hf.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hx => ⟨hx,hy⟩)

private theorem intervalIntegrable_unitSquare_outer {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry unitSquare) :
    IntervalIntegrable (fun y => ∫ x in (0 : ℝ)..1, f x y) volume 0 1 := by
  let ext (y x : ℝ) := f (restrictToInterval 0 1 x) (restrictToInterval 0 1 y)
  have hproj : Continuous (fun p : ℝ × ℝ =>
      (restrictToInterval 0 1 p.2, restrictToInterval 0 1 p.1)) :=
    ((continuous_restrictToInterval 0 1).comp continuous_snd).prodMk
      ((continuous_restrictToInterval 0 1).comp continuous_fst)
  have hcont : Continuous ext.uncurry := hf.comp_continuous hproj
    (fun p => ⟨restrictToInterval_mem zero_le_one p.2, restrictToInterval_mem zero_le_one p.1⟩)
  have hIntegral : Continuous (fun y => ∫ x in (0 : ℝ)..1, ext y x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := ext) (μ := volume) hcont 0 1
  apply (hIntegral.intervalIntegrable 0 1).congr_uIoo
  intro y hy
  have hy' := uIoo_subset_uIcc_self hy
  rw [uIcc_of_le zero_le_one] at hy'
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro x hx
  simp only [ext, restrictToInterval_eq hx, restrictToInterval_eq hy']

/-- Linearity of the oriented square integral under continuity on that square. -/
theorem integral_unitSquare_sub {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry unitSquare) (hg : ContinuousOn g.uncurry unitSquare) :
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f x y - g x y) =
      (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f x y) -
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, g x y := by
  rw [← intervalIntegral.integral_sub (intervalIntegrable_unitSquare_outer hf)
    (intervalIntegrable_unitSquare_outer hg)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro y hy
  exact intervalIntegral.integral_sub (intervalIntegrable_unitSquare_inner hf hy)
    (intervalIntegrable_unitSquare_inner hg hy)

end SKEFTHawking.TopologicalBand

namespace SKEFTHawking.TopologicalBand
open Function MeasureTheory Matrix Set SKEFTHawking.Topological

/-- The iterated chart integral has the same order convention as the
rectangular integral once its density is continuous on the closed square. -/
theorem integral_unitSquare_swap {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry unitSquare) :
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f x y) =
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f x y := by
  symm
  apply intervalIntegral_intervalIntegral_swap
  simp only [uIoc_of_le zero_le_one]
  exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem parametricDensity_continuousOn {F : Chart3 → Vector3} {n : ℝ → ℝ → Vector3}
    {τ : ℝ} (hF : ∀ z ∈ unitSquare, ContDiffAt ℝ 2 F (τ,z.1,z.2))
    (he : (fun s t => F (τ,s,t)) = n) :
    ContinuousOn (sphereParametricDensity n).uncurry unitSquare := by
  have hC : ContinuousOn (fun z : ℝ × ℝ =>
      sphereDensityInDirections F firstDir secondDir (τ,z.1,z.2)) unitSquare := by
    intro z hz
    have hφ : Continuous (fun z : ℝ × ℝ => (τ,z.1,z.2)) := by fun_prop
    exact ContinuousAt.continuousWithinAt
      ((contDiffAt_sphereDensity (hF z hz) firstDir secondDir).continuousAt.comp
        (f := fun w : ℝ × ℝ => (τ,w.1,w.2)) (x := z) hφ.continuousAt)
  apply hC.congr
  intro z hz
  exact ((sphereSpatialDensity_eq_parametric ((hF z hz).differentiableAt (by norm_num))).trans
    (congrArg (fun e => sphereParametricDensity e z.1 z.2) he)).symm

private theorem firstEdgeDensity_continuousOn {F : Chart3 → Vector3} {e : ℝ → ℝ → Vector3} {y : ℝ}
    (hF : ∀ z ∈ unitSquare, ContDiffAt ℝ 2 F (z.2,z.1,y))
    (he : (fun τ x => F (τ,x,y)) = e) :
    ContinuousOn (fun z : ℝ × ℝ => sphereHomotopyEdgeDensity e z.2 z.1) unitSquare := by
  have hC : ContinuousOn (fun z : ℝ × ℝ =>
      sphereDensityInDirections F timeDir firstDir (z.2,z.1,y)) unitSquare := by
    intro z hz
    have hφ : Continuous (fun z : ℝ × ℝ => (z.2,z.1,y)) := by fun_prop
    exact ContinuousAt.continuousWithinAt
      ((contDiffAt_sphereDensity (hF z hz) timeDir firstDir).continuousAt.comp
        (f := fun w : ℝ × ℝ => (w.2,w.1,y)) (x := z) hφ.continuousAt)
  apply hC.congr
  intro z hz
  exact ((sphereDensityInDirections_first_edge ((hF z hz).differentiableAt (by norm_num))).trans
    (congrArg (fun e => sphereHomotopyEdgeDensity e z.2 z.1) he)).symm

private theorem secondEdgeDensity_continuousOn {F : Chart3 → Vector3} {e : ℝ → ℝ → Vector3} {x : ℝ}
    (hF : ∀ z ∈ unitSquare, ContDiffAt ℝ 2 F (z.2,x,z.1))
    (he : (fun τ y => F (τ,x,y)) = e) :
    ContinuousOn (fun z : ℝ × ℝ => sphereHomotopyEdgeDensity e z.2 z.1) unitSquare := by
  have hC : ContinuousOn (fun z : ℝ × ℝ =>
      sphereDensityInDirections F timeDir secondDir (z.2,x,z.1)) unitSquare := by
    intro z hz
    have hφ : Continuous (fun z : ℝ × ℝ => (z.2,x,z.1)) := by fun_prop
    exact ContinuousAt.continuousWithinAt
      ((contDiffAt_sphereDensity (hF z hz) timeDir secondDir).continuousAt.comp
        (f := fun w : ℝ × ℝ => (w.2,x,w.1)) (x := z) hφ.continuousAt)
  apply hC.congr
  intro z hz
  exact ((sphereDensityInDirections_second_edge ((hF z hz).differentiableAt (by norm_num))).trans
    (congrArg (fun e => sphereHomotopyEdgeDensity e z.2 z.1) he)).symm

end SKEFTHawking.TopologicalBand

namespace SKEFTHawking.TopologicalBand
open Function MeasureTheory Matrix Set SKEFTHawking.Topological
noncomputable section

/-- Area of the occupied field pulled back along one oriented Cartesian triangle. -/
def sphereChartTriangleArea (f : Plane → Vector3) (p q r : Plane) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
    sphereParametricDensity (fun x y => f (duffy p q r x y)) s t

/-- Total flux of an oriented edge from smooth field to affine interpolant. -/
def sphereTriangleEdgeFlux (f : Plane → Vector3) (p q : Plane) (a b : Vector3) : ℝ :=
  ∫ τ in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
    sphereHomotopyEdgeDensity (hemisphereEdgeHomotopy f p q a b) τ t

theorem orientedAffineTriangleArea_sub_chartArea
    (f : Plane → Vector3) (p q r : Plane) (axis a b c : Vector3)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (duffy p q r s t))
    (hPos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 < axis ⬝ᵥ f (duffy p q r s t))
    (hUnit : ∀ z, dNormSq (f z) = 1)
    (ha : 0 < axis ⬝ᵥ a) (hb : 0 < axis ⬝ᵥ b) (hc : 0 < axis ⬝ᵥ c) :
    orientedAffineTriangleArea a b c - sphereChartTriangleArea f p q r =
      sphereTriangleEdgeFlux f p q a b + sphereTriangleEdgeFlux f q r b c -
      sphereTriangleEdgeFlux f p r a c := by
  let H := triangleHemisphereHomotopy f p q r a b c
  have hReg (z : Chart3) (hz : z ∈ unitChart) :=
    (actual_triangle_flux_regularity hf hPos ha hb hc z hz).1
  have hFin := parametricDensity_continuousOn (F := H) (τ := 1)
    (n := normalizedAffineTriangle a b c)
    (fun z hz => hReg (1,z.1,z.2) ⟨⟨zero_le_one,le_rfl⟩,hz.1,hz.2⟩)
    (funext fun x => funext (triangleHemisphereHomotopy_finish f p q r a b c x))
  have hStart := parametricDensity_continuousOn (F := H) (τ := 0)
    (n := fun x y => f (duffy p q r x y))
    (fun z hz => hReg (0,z.1,z.2) ⟨⟨le_rfl,zero_le_one⟩,hz.1,hz.2⟩)
    (funext fun _ => funext fun _ => triangleHemisphereHomotopy_start (hUnit _) a b c)
  have hAB := firstEdgeDensity_continuousOn (F := H) (y := 0)
    (e := hemisphereEdgeHomotopy f p q a b)
    (fun z hz => hReg (z.2,z.1,0) ⟨hz.2,hz.1,⟨le_rfl,zero_le_one⟩⟩)
    (funext fun τ => funext (triangleHemisphereHomotopy_edgeAB f p q r a b c τ))
  have hBC := secondEdgeDensity_continuousOn (F := H) (x := 1)
    (e := hemisphereEdgeHomotopy f q r b c)
    (fun z hz => hReg (z.2,1,z.1) ⟨hz.2,⟨zero_le_one,le_rfl⟩,hz.1⟩)
    (funext fun τ => funext (triangleHemisphereHomotopy_edgeBC f p q r a b c τ))
  have hAC := firstEdgeDensity_continuousOn (F := H) (y := 1)
    (e := hemisphereEdgeHomotopy f p r a c)
    (fun z hz => hReg (z.2,z.1,1) ⟨hz.2,hz.1,⟨zero_le_one,le_rfl⟩⟩)
    (funext fun τ => funext (triangleHemisphereHomotopy_edgeAC f p q r a b c τ))
  change (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
      sphereParametricDensity (normalizedAffineTriangle a b c) s t) -
      sphereChartTriangleArea f p q r = _
  unfold sphereChartTriangleArea
  rw [← integral_unitSquare_sub hFin hStart,
    admitted_sphere_triangle_change f p q r axis a b c hf hPos hUnit ha hb hc]
  let abD (x τ : ℝ) := sphereHomotopyEdgeDensity (hemisphereEdgeHomotopy f p q a b) τ x
  let bcD (x τ : ℝ) := sphereHomotopyEdgeDensity (hemisphereEdgeHomotopy f q r b c) τ x
  let acD (x τ : ℝ) := sphereHomotopyEdgeDensity (hemisphereEdgeHomotopy f p r a c) τ x
  have habC : ContinuousOn abD.uncurry unitSquare := hAB
  have hbcC : ContinuousOn bcD.uncurry unitSquare := hBC
  have hacC : ContinuousOn acD.uncurry unitSquare := hAC
  have hmC : ContinuousOn (fun x τ => acD x τ - abD x τ).uncurry unitSquare := hacC.sub habC
  have hsplit := intervalIntegral.integral_sub (intervalIntegrable_unitSquare_outer hbcC)
    (intervalIntegrable_unitSquare_outer hmC)
  have hInner := integral_unitSquare_sub hacC habC
  dsimp only [abD, bcD, acD] at hsplit hInner
  rw [hsplit, hInner]
  unfold sphereTriangleEdgeFlux
  ring

end
end SKEFTHawking.TopologicalBand

namespace SKEFTHawking.TopologicalBand
open Function Matrix MeasureTheory Set SKEFTHawking.Topological
noncomputable section

theorem continuous_cartesianSphereDensity {f : Plane → Vector3}
    (hf : ContDiff ℝ 2 f) : Continuous (cartesianSphereDensity f) := by
  have hD : Continuous (fderiv ℝ f) :=
    continuous_iff_continuousAt.mpr fun _ => hf.contDiffAt.continuousAt_fderiv (by norm_num)
  have hP (v : Plane) : Continuous (fun p => fderiv ℝ f p v) :=
    (ContinuousLinearMap.apply ℝ Vector3 v).continuous.comp hD
  have h0 := hf.continuous
  have hx := hP (1,0)
  have hy := hP (0,1)
  unfold cartesianSphereDensity
  simp only [sphereAreaDensity, dotProduct, cross_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  fun_prop

private theorem duffy_lowerCell (a b h k s t : ℝ) :
    duffy (a,b) (a+h,b) (a+h,b+k) s t = lowerChart a b h k s t := by
  ext <;> simp [duffy, segment, lowerChart] <;> ring

private theorem duffy_upperCell (a b h k s t : ℝ) :
    duffy (a,b) (a+h,b+k) (a,b+k) s t = upperChart a b h k s t := by
  ext <;> simp [duffy, segment, upperChart] <;> ring

private theorem sphereParametricDensity_vectorDerivs (n : ℝ → ℝ → Vector3) (s t : ℝ)
    (hs : DifferentiableAt ℝ (fun x => n x t) s) (ht : DifferentiableAt ℝ (n s) t) :
    sphereParametricDensity n s t =
      sphereAreaDensity (n s t) (deriv (fun x => n x t) s) (deriv (n s) t) := by
  have hds : (fun i => deriv (fun x => n x t i) s) = deriv (fun x => n x t) s := by
    funext i
    exact (coordinate_deriv hs.hasDerivAt i).deriv
  have hdt : (fun i => deriv (fun y => n s y i) t) = deriv (n s) t := by
    funext i
    exact (coordinate_deriv ht.hasDerivAt i).deriv
  simp only [sphereParametricDensity, hds, hdt]

/-- The two analytic triangle pullbacks in one rectangular cell account for
the whole analytic Cartesian area of the cell, with its oriented Jacobian. -/
theorem chartTriangles_add_eq_cartesianCell (f : Plane → Vector3)
    (hf : ContDiff ℝ 2 f) (a b h k : ℝ) :
    sphereChartTriangleArea f (a,b) (a+h,b) (a+h,b+k) +
      sphereChartTriangleArea f (a,b) (a+h,b+k) (a,b+k) =
    ∫ x in a..a+h, ∫ y in b..b+k, cartesianSphereDensity f (x,y) := by
  have hDiffer (p : Plane) : DifferentiableAt ℝ f p := hf.contDiffAt.differentiableAt (by norm_num)
  have hlo (s t : ℝ) :
      sphereParametricDensity (fun x y => f (lowerChart a b h k x y)) s t =
      cartesianSphereDensity f (a+h*s,b+k*s*t) * (h*k*s) := by
    have hx : DifferentiableAt ℝ (fun x => lowerChart a b h k x t) s := by
      unfold lowerChart
      fun_prop
    have hy : DifferentiableAt ℝ (lowerChart a b h k s) t := by
      unfold lowerChart
      fun_prop
    rw [sphereParametricDensity_vectorDerivs _
      _ _ ((hDiffer _).comp s hx) ((hDiffer _).comp t hy),
      sphereAreaDensity_lowerDuffy f a b h k s t (hDiffer _)]
    exact mul_comm _ _
  have hhi (s t : ℝ) :
      sphereParametricDensity (fun x y => f (upperChart a b h k x y)) s t =
      cartesianSphereDensity f (a+h*s*(1-t),b+k*s) * (h*k*s) := by
    have hx : DifferentiableAt ℝ (fun x => upperChart a b h k x t) s := by
      unfold upperChart
      fun_prop
    have hy : DifferentiableAt ℝ (upperChart a b h k s) t := by
      unfold upperChart
      fun_prop
    rw [sphereParametricDensity_vectorDerivs _
      _ _ ((hDiffer _).comp s hx) ((hDiffer _).comp t hy),
      sphereAreaDensity_upperDuffy f a b h k s t (hDiffer _)]
    exact mul_comm _ _
  let lo (s t : ℝ) := cartesianSphereDensity f (a+h*s,b+k*s*t) * (h*k*s)
  let hi (s t : ℝ) := cartesianSphereDensity f (a+h*s*(1-t),b+k*s) * (h*k*s)
  have hC := continuous_cartesianSphereDensity hf
  have hl : Continuous lo.uncurry := ((hC.comp (show Continuous
    (fun p : ℝ × ℝ => (a+h*p.1,b+k*p.1*p.2)) by fun_prop)).mul (by fun_prop))
  have hh : Continuous hi.uncurry := ((hC.comp (show Continuous
    (fun p : ℝ × ℝ => (a+h*p.1*(1-p.2),b+k*p.1)) by fun_prop)).mul (by fun_prop))
  unfold sphereChartTriangleArea
  simp_rw [duffy_lowerCell, duffy_upperCell, hlo, hhi]
  change (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, lo s t) +
    (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, hi s t) = _
  rw [integral_unitSquare_swap hl.continuousOn, integral_unitSquare_swap hh.continuousOn]
  exact orientedDuffy_cell_integrals_add (fun x y => cartesianSphereDensity f (x,y))
    hC a b h k

end
end SKEFTHawking.TopologicalBand

namespace SKEFTHawking.TopologicalBand
open Matrix MeasureTheory Set SKEFTHawking.Topological
noncomputable section

private theorem segment_translate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b v : E) (t : ℝ) : segment (a+v) (b+v) t = segment a b t + v := by
  unfold segment
  have hx : b + v - (a + v) = b - a := by abel
  rw [hx]
  abel

private theorem segment_reverse {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : E) (t : ℝ) : segment b a t = segment a b (1-t) := by
  unfold segment
  rw [sub_smul, one_smul, smul_sub, smul_sub]
  abel

/-- The edge interpolant with actual endpoint samples. -/
def occupiedSphereEdgeFlux (f : Plane → Vector3) (p q : Plane) : ℝ :=
  sphereTriangleEdgeFlux f p q (f p) (f q)

theorem occupiedSphereEdgeFlux_translate (f : Plane → Vector3) (p q v : Plane)
    (hperiod : ∀ z, f (z+v) = f z) :
    occupiedSphereEdgeFlux f (p+v) (q+v) = occupiedSphereEdgeFlux f p q := by
  unfold occupiedSphereEdgeFlux sphereTriangleEdgeFlux
  have he : hemisphereEdgeHomotopy f (p+v) (q+v) (f (p+v)) (f (q+v)) =
      hemisphereEdgeHomotopy f p q (f p) (f q) := by
    funext τ t
    simp only [hemisphereEdgeHomotopy, hperiod, segment_translate]
  rw [he]

private theorem density_neg_last (p v w : Vector3) :
    sphereAreaDensity p v (-w) = -sphereAreaDensity p v w := by
  simp [sphereAreaDensity, dotProduct, cross_apply, Fin.sum_univ_three]
  ring

private theorem sphereHomotopyEdgeDensity_reverse (e : ℝ → ℝ → Vector3) (τ s : ℝ)
    (hs : DifferentiableAt ℝ (e τ) (1-s)) :
    sphereHomotopyEdgeDensity (fun t v => e t (1-v)) τ s = -sphereHomotopyEdgeDensity e τ (1-s) := by
  have hRev : HasDerivAt (fun v : ℝ => 1-v) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub 1
  have hr : deriv (fun v => e τ (1-v)) s = -deriv (e τ) (1-s) := by
    simpa only [Function.comp_def, neg_one_smul] using (hs.hasDerivAt.scomp s hRev).deriv
  simp only [sphereHomotopyEdgeDensity, hr, density_neg_last]

private theorem integrated_edge_reverse (e : ℝ → ℝ → Vector3)
    (hd : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (e τ) s) :
    (∫ τ in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
      sphereHomotopyEdgeDensity (fun t v => e t (1-v)) τ s) =
      -(∫ τ in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, sphereHomotopyEdgeDensity e τ s) := by
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro τ hτ
  calc
    _ = ∫ s in (0 : ℝ)..1, -sphereHomotopyEdgeDensity e τ (1-s) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro s hs
      exact sphereHomotopyEdgeDensity_reverse e τ s (hd τ hτ (1-s)
        ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩)
    _ = _ := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left]
      simp

/-- Reversing a shared physical edge negates its time-integrated flux. -/
theorem occupiedSphereEdgeFlux_reverse (f : Plane → Vector3) (p q : Plane)
    (hf : ContDiff ℝ 2 f) (u : Vector3)
    (hPos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < u ⬝ᵥ f (segment p q t)) :
    occupiedSphereEdgeFlux f q p = -occupiedSphereEdgeFlux f p q := by
  let e := hemisphereEdgeHomotopy f p q (f p) (f q)
  have hE : hemisphereEdgeHomotopy f q p (f q) (f p) = fun τ s => e τ (1-s) := by
    funext τ s
    simp only [e, hemisphereEdgeHomotopy, segment_reverse p q, segment_reverse (f p) (f q)]
  unfold occupiedSphereEdgeFlux sphereTriangleEdgeFlux
  rw [hE]
  apply integrated_edge_reverse
  intro τ hτ s hs
  let A (t : ℝ) := f (segment p q t)
  let B (t : ℝ) := segment (f p) (f q) t
  have hsA : ContDiffAt ℝ 2 A s := by
    unfold A segment
    fun_prop
  have hsB : ContDiffAt ℝ 2 B s := by
    unfold B segment
    fun_prop
  have hp : 0 < u ⬝ᵥ f p := by simpa [segment_zero] using hPos 0 ⟨le_rfl, zero_le_one⟩
  have hq : 0 < u ⬝ᵥ f q := by simpa [segment_one] using hPos 1 ⟨zero_le_one, le_rfl⟩
  have hC := contDiffAt_sphereHemisphereHomotopy hsA hsB (hPos s hs) (segment_axis_pos hp hq hs) hτ
  have hinj : ContDiffAt ℝ 2 (fun s : ℝ => (τ,s)) s := by fun_prop
  exact (hC.comp s hinj).differentiableAt (by norm_num)

end
end SKEFTHawking.TopologicalBand

namespace SKEFTHawking.TopologicalBand
open Matrix MeasureTheory Set SKEFTHawking.Topological
noncomputable section

private theorem lowerChart_mem_cell (a b h k s t : ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    lowerChart a b h k s t ∈ Icc (a,b) (a+h,b+k) := by
  simp only [lowerChart, Set.mem_Icc, Prod.le_def]
  exact ⟨⟨by linarith [mul_nonneg hh hs.1],
      by linarith [mul_nonneg (mul_nonneg hk hs.1) ht.1]⟩,
    ⟨by linarith [mul_le_of_le_one_right hh hs.2],
      by linarith [mul_le_of_le_one_right (mul_nonneg hk hs.1) ht.2,
        mul_le_of_le_one_right hk hs.2]⟩⟩

private theorem upperChart_mem_cell (a b h k s t : ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    upperChart a b h k s t ∈ Icc (a,b) (a+h,b+k) := by
  simp only [upperChart, Set.mem_Icc, Prod.le_def]
  exact ⟨⟨by linarith [mul_nonneg (mul_nonneg hh hs.1) (sub_nonneg.mpr ht.2)],
      by linarith [mul_nonneg hk hs.1]⟩,
    ⟨by linarith [mul_le_of_le_one_right (mul_nonneg hh hs.1) (by linarith only [ht.1] : 1-t ≤ 1),
        mul_le_of_le_one_right hh hs.2],
      by linarith [mul_le_of_le_one_right hk hs.2]⟩⟩

/-- Summing the two affine-normalized triangle areas in a cell differs
from its analytic Cartesian area only by the four oriented outer-edge fluxes. -/
theorem occupiedCell_area_sub_cartesianArea
    (f : Plane → Vector3) (α β h k : ℝ) (axis : Vector3)
    (hf : ContDiff ℝ 2 f) (hUnit : ∀ z, dNormSq (f z) = 1)
    (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hPos : ∀ z ∈ Icc (α,β) (α+h,β+k), 0 < axis ⬝ᵥ f z) :
    let p := (α,β)
    let q := (α+h,β)
    let r := (α+h,β+k)
    let s := (α,β+k)
    (orientedAffineTriangleArea (f p) (f q) (f r) +
      orientedAffineTriangleArea (f p) (f r) (f s)) -
      (∫ x in α..α+h, ∫ y in β..β+k, cartesianSphereDensity f (x,y)) =
    occupiedSphereEdgeFlux f p q + occupiedSphereEdgeFlux f q r -
      occupiedSphereEdgeFlux f s r - occupiedSphereEdgeFlux f p s := by
  dsimp only
  let p := (α,β)
  let q := (α+h,β)
  let r := (α+h,β+k)
  let s := (α,β+k)
  have hp : 0 < axis ⬝ᵥ f p := hPos p
    ⟨le_rfl, Prod.le_def.mpr ⟨by linarith,by linarith⟩⟩
  have hq : 0 < axis ⬝ᵥ f q := hPos q
    ⟨Prod.le_def.mpr ⟨by linarith,le_rfl⟩,Prod.le_def.mpr ⟨le_rfl,by linarith⟩⟩
  have hr : 0 < axis ⬝ᵥ f r := hPos r
    ⟨Prod.le_def.mpr ⟨by linarith,by linarith⟩,le_rfl⟩
  have hs : 0 < axis ⬝ᵥ f s := hPos s
    ⟨Prod.le_def.mpr ⟨le_rfl,by linarith⟩,Prod.le_def.mpr ⟨by linarith,le_rfl⟩⟩
  have hlo (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      0 < axis ⬝ᵥ f (duffy p q r x y) := by
    change 0 < axis ⬝ᵥ f (duffy (α,β) (α+h,β) (α+h,β+k) x y)
    rw [duffy_lowerCell]
    exact hPos _ (lowerChart_mem_cell α β h k x y hh hk hx hy)
  have hhi (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      0 < axis ⬝ᵥ f (duffy p r s x y) := by
    change 0 < axis ⬝ᵥ f (duffy (α,β) (α+h,β+k) (α,β+k) x y)
    rw [duffy_upperCell]
    exact hPos _ (upperChart_mem_cell α β h k x y hh hk hx hy)
  have hTop (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      0 < axis ⬝ᵥ f (segment s r x) := by
    have he : segment s r x = (α+h*x,β+k) := by
      ext <;> simp [s,r,segment,mul_comm]
    rw [he]
    apply hPos
    exact ⟨Prod.le_def.mpr ⟨by linarith [mul_nonneg hh hx.1],by linarith⟩,
      Prod.le_def.mpr ⟨by linarith [mul_le_of_le_one_right hh hx.2],le_rfl⟩⟩
  have h1 := orientedAffineTriangleArea_sub_chartArea f p q r axis (f p) (f q) (f r)
    (fun _ _ _ _ => hf.contDiffAt) hlo hUnit hp hq hr
  have h2 := orientedAffineTriangleArea_sub_chartArea f p r s axis (f p) (f r) (f s)
    (fun _ _ _ _ => hf.contDiffAt) hhi hUnit hp hr hs
  have hcell : sphereChartTriangleArea f p q r + sphereChartTriangleArea f p r s =
      ∫ x in α..α+h, ∫ y in β..β+k, cartesianSphereDensity f (x,y) :=
    chartTriangles_add_eq_cartesianCell f hf α β h k
  have hreverse := occupiedSphereEdgeFlux_reverse f s r hf axis hTop
  unfold occupiedSphereEdgeFlux at hreverse ⊢
  change (orientedAffineTriangleArea (f p) (f q) (f r) +
      orientedAffineTriangleArea (f p) (f r) (f s)) -
      (∫ x in α..α+h, ∫ y in β..β+k, cartesianSphereDensity f (x,y)) = _
  linarith only [h1,h2,hcell,hreverse]

end
end SKEFTHawking.TopologicalBand
