import SKEFTHawking.TopologicalBand.BlochProjectorPhase
import SKEFTHawking.TopologicalBand.SphereAreaCellCharts
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Pauli formula for the occupied rank-one area density
-/

namespace SKEFTHawking.TopologicalBand
open Matrix MeasureTheory SKEFTHawking.Topological

noncomputable section

private abbrev Vector3 := Fin 3 → ℝ

private theorem neg_normalized_determinant (d px py : Vector3) {r : ℝ} (hr : r ≠ 0)
    (rx ry : ℝ) :
    sphereAreaDensity (fun i => -d i / r)
      (fun i => (-px i * r - (-d i) * rx) / r ^ 2)
      (fun i => (-py i * r - (-d i) * ry) / r ^ 2) =
        -sphereAreaDensity d px py / r ^ 3 := by
  simp only [sphereAreaDensity, dotProduct, Fin.sum_univ_three, cross_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp [hr]
  ring

/-- Normalized occupied-band sphere-area density in the increasing chart orientation. -/
def occupiedAreaDensity (d : ℝ × ℝ → Vector3) (p : ℝ × ℝ) : ℝ :=
  sphereAreaDensity (occupiedBlochVector (d p))
    (fun i => deriv (fun x => occupiedBlochVector (d (x,p.2)) i) p.1)
    (fun i => deriv (fun y => occupiedBlochVector (d (p.1,y)) i) p.2)

/-- The Pauli field density for the occupied convention `-d / ‖d‖`.
The minus sign is the antipodal sign of normalizing the occupied vector. -/
theorem occupiedAreaDensity_eq_neg_pauli {d : ℝ × ℝ → Vector3} {p : ℝ × ℝ}
    (hg : d p ≠ 0)
    (hX : ∀ i, DifferentiableAt ℝ (fun x => d (x,p.2) i) p.1)
    (hY : ∀ i, DifferentiableAt ℝ (fun y => d (p.1,y) i) p.2) :
    occupiedAreaDensity d p =
      -sphereAreaDensity (d p) (fun i => deriv (fun x => d (x,p.2) i) p.1)
        (fun i => deriv (fun y => d (p.1,y) i) p.2) /
        Real.sqrt (dNormSq (d p)) ^ 3 := by
  let r := Real.sqrt (dNormSq (d p))
  have hr : 0 < r := blochPauli_gap_pos _ hg
  have hsq : dNormSq (d p) ≠ 0 := (Real.sqrt_pos.mp hr).ne'
  have hnx : DifferentiableAt ℝ (fun x => Real.sqrt (dNormSq (d (x,p.2)))) p.1 :=
    ((((hX 0).pow 2).add ((hX 1).pow 2)).add ((hX 2).pow 2)).sqrt hsq
  have hny : DifferentiableAt ℝ (fun y => Real.sqrt (dNormSq (d (p.1,y)))) p.2 :=
    ((((hY 0).pow 2).add ((hY 1).pow 2)).add ((hY 2).pow 2)).sqrt hsq
  have hn (q : ℝ × ℝ) (i : Fin 3) :
      occupiedBlochVector (d q) i = -d q i / Real.sqrt (dNormSq (d q)) := by
    simp [occupiedBlochVector, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hdX : (fun i => deriv (fun x => occupiedBlochVector (d (x,p.2)) i) p.1) =
      (fun i => (-deriv (fun x => d (x,p.2) i) p.1 * r - (-d p i) *
        deriv (fun x => Real.sqrt (dNormSq (d (x,p.2)))) p.1) / r ^ 2) := by
    funext i
    simp only [hn]
    exact ((hX i).hasDerivAt.neg.fun_div hnx.hasDerivAt hr.ne').deriv
  have hdY : (fun i => deriv (fun y => occupiedBlochVector (d (p.1,y)) i) p.2) =
      (fun i => (-deriv (fun y => d (p.1,y) i) p.2 * r - (-d p i) *
        deriv (fun y => Real.sqrt (dNormSq (d (p.1,y)))) p.2) / r ^ 2) := by
    funext i
    simp only [hn]
    exact ((hY i).hasDerivAt.neg.fun_div hny.hasDerivAt hr.ne').deriv
  have hz : occupiedBlochVector (d p) = fun i => -d p i / r := funext (hn p)
  rw [occupiedAreaDensity, hdX, hdY, hz]
  exact neg_normalized_determinant (d p) _ _ hr.ne' _ _

/-- The integrated normalization agrees with the negative Pauli pullback
density on the increasing chart `(0, 2π]²`. -/
theorem occupiedPauli_integral_coordinate_identity {d : ℝ × ℝ → Vector3}
    (hs : ContDiff ℝ 1 d)
    (hg : ∀ p ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi), d p ≠ 0) :
    (4 * Real.pi)⁻¹ * (∫ p in Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi),
      occupiedAreaDensity d p) =
    -((4 * Real.pi)⁻¹) * (∫ p in Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi),
      sphereAreaDensity (d p) (fun i => deriv (fun x => d (x,p.2) i) p.1)
        (fun i => deriv (fun y => d (p.1,y) i) p.2) / Real.sqrt (dNormSq (d p)) ^ 3) := by
  let S := Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi)
  let q := fun p : ℝ × ℝ => sphereAreaDensity (d p)
    (fun i => deriv (fun x => d (x,p.2) i) p.1)
    (fun i => deriv (fun y => d (p.1,y) i) p.2) / Real.sqrt (dNormSq (d p)) ^ 3
  change (4 * Real.pi)⁻¹ * (∫ p in S, occupiedAreaDensity d p) =
    -((4 * Real.pi)⁻¹) * (∫ p in S, q p)
  have hpoint (p : ℝ × ℝ) (hp : p ∈ S) : occupiedAreaDensity d p = -q p := by
    have hX (i : Fin 3) : DifferentiableAt ℝ (fun x => d (x,p.2) i) p.1 := by
      have hC : ContDiff ℝ 1 (fun x : ℝ => d (x,p.2) i) :=
        (contDiff_pi.mp hs i).comp (contDiff_id.prodMk contDiff_const)
      exact (hC.differentiable (by norm_num)).differentiableAt
    have hY (i : Fin 3) : DifferentiableAt ℝ (fun y => d (p.1,y) i) p.2 := by
      have hC : ContDiff ℝ 1 (fun y : ℝ => d (p.1,y) i) :=
        (contDiff_pi.mp hs i).comp (contDiff_const.prodMk contDiff_id)
      exact (hC.differentiable (by norm_num)).differentiableAt
    rw [occupiedAreaDensity_eq_neg_pauli (hg p ⟨Set.Ioc_subset_Icc_self hp.1,
      Set.Ioc_subset_Icc_self hp.2⟩) hX hY]
    exact neg_div _ _
  rw [setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) hpoint, integral_neg,
    mul_neg, neg_mul]


end

end SKEFTHawking.TopologicalBand

namespace SKEFTHawking.TopologicalBand
open Matrix SKEFTHawking.Topological

/-- The Fréchet and coordinate derivative descriptions give the same oriented
density of the occupied field. -/
theorem cartesianSphereDensity_occupied_eq {d : ℝ × ℝ → Fin 3 → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun q => occupiedBlochVector (d q)) p) :
    cartesianSphereDensity (fun q => occupiedBlochVector (d q)) p = occupiedAreaDensity d p := by
  let f := fun q => occupiedBlochVector (d q)
  have hx : HasDerivAt (fun x : ℝ => (x,p.2)) (1,0) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hy : HasDerivAt (fun y : ℝ => (p.1,y)) (0,1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  have h₁ : fderiv ℝ f p (1,0) = fun i => deriv (fun x => f (x,p.2) i) p.1 := by
    funext i
    have hd := hf.hasFDerivAt.comp_hasDerivAt p.1 hx
    let coordinate : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hi := (coordinate.hasFDerivAt.comp_hasDerivAt p.1 hd).deriv
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, coordinate, f] using hi.symm
  have h₂ : fderiv ℝ f p (0,1) = fun i => deriv (fun y => f (p.1,y) i) p.2 := by
    funext i
    have hd := hf.hasFDerivAt.comp_hasDerivAt p.2 hy
    let coordinate : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hi := (coordinate.hasFDerivAt.comp_hasDerivAt p.2 hd).deriv
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, coordinate, f] using hi.symm
  change sphereAreaDensity (f p) (fderiv ℝ f p (1,0)) (fderiv ℝ f p (0,1)) = _
  rw [h₁, h₂]
  rfl

end SKEFTHawking.TopologicalBand
