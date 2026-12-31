import SKEFTHawking.L3StationaryNozzle
import SKEFTHawking.ExactSolutions

/-!
# Local nonaffinity in stationary spherical Painlevé–Gullstrand coordinates

Use coordinates (t,z,θ,φ), with z a translated or reflected radial coordinate
in the applications. The longitudinal block has unit sound speed and conformal
factor. The angular metric varies, but the time norm has no angular dependence.
All statements are local to this chart. No global event horizon is inferred.
-/

namespace SKEFTHawking.SphericalStationaryHorizon

open L3StationaryNozzle AcousticMetric ExactSolutions

noncomputable section

/-- Positive areal radius and regular polar coordinates. -/
def Regular (r : ℝ → ℝ) (q : Axis → ℝ) : Prop :=
  0 < r (q axialAxis) ∧ Real.sin (q transverseAxis) ≠ 0

/-- The spherical metric with velocity measured along z. -/
def metric (r v : ℝ → ℝ) (q : Axis → ℝ) : Matrix Axis Axis ℝ :=
  let R := r (q axialAxis)
  Matrix.fromBlocks (acousticMetric (v (q axialAxis)) 1 1) 0 0
    !![R ^ 2, 0; 0, R ^ 2 * Real.sin (q transverseAxis) ^ 2]

/-- Contravariant components on the regular chart. -/
def inverse (r v : ℝ → ℝ) (q : Axis → ℝ) : Matrix Axis Axis ℝ :=
  let R := r (q axialAxis)
  Matrix.fromBlocks (acousticMetricInv (v (q axialAxis)) 1 1) 0 0
    !![(R ^ 2)⁻¹, 0; 0, (R ^ 2 * Real.sin (q transverseAxis) ^ 2)⁻¹]

theorem metric_inverse (r v : ℝ → ℝ) (q : Axis → ℝ) (hq : Regular r q) :
    metric r v q * inverse r v q = 1 := by
  have hr := hq.1.ne'
  have hs := hq.2
  simp only [metric, inverse, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, acousticMetric_inv_correct _ _ _ one_ne_zero one_ne_zero]
  have hang : !![r (q axialAxis) ^ 2, 0; 0, r (q axialAxis) ^ 2 * Real.sin (q transverseAxis) ^ 2] *
      !![(r (q axialAxis) ^ 2)⁻¹, 0;
         0, (r (q axialAxis) ^ 2 * Real.sin (q transverseAxis) ^ 2)⁻¹] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hr]
    field_simp
  rw [hang]
  simp

/-- The full coordinate Γⁱ_tt expression for the spherical metric. -/
def gammaTT (r v : ℝ → ℝ) (q : Axis → ℝ) (i : Axis) : ℝ :=
  (∑ j, inverse r v q i j * (coordPartial (fun x ↦ metric r v x j timeAxis) q timeAxis +
    coordPartial (fun x ↦ metric r v x timeAxis j) q timeAxis -
    coordPartial (fun x ↦ metric r v x timeAxis timeAxis) q j)) / 2

theorem stationary (r v : ℝ → ℝ) (q : Axis → ℝ) (δ : ℝ) :
    metric r v (q + δ • timeVector) = metric r v q := by
  simp [metric, timeVector, axialAxis, transverseAxis, timeAxis]

/-- Only the longitudinal inverse column contributes for radial velocity.
This algebraic equality extends to totalized expressions even at coordinate poles. -/
theorem gammaTT_eq (r v : ℝ → ℝ) (q : Axis → ℝ) (i : Axis) :
    gammaTT r v q i = christoffelTT 1 (fun z _ ↦ v z) (fun _ _ ↦ 1) q i := by
  unfold gammaTT christoffelTT
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  cases j with
  | inl j =>
    cases i <;> simp [inverse, liftInverse, metric, stationaryMetric, liftMetric, timeAxis]
  | inr j =>
    simp [metric, stationaryMetric, liftMetric, coordPartial, Function.update,
      timeAxis, axialAxis]

/-- At z = 0 the generator ∂t is normal, null and has signed nonaffinity κ.
The inverse identity certifies that the coordinate calculation is on a regular metric. -/
structure HorizonAt (r v : ℝ → ℝ) (q : Axis → ℝ) (κ : ℝ) : Prop where
  regular : Regular r q
  surface : q ∈ sonicSurface
  differentiable : ∀ i j, DifferentiableAt ℝ (fun x ↦ metric r v x i j) q
  inv : metric r v q * inverse r v q = 1
  normal : ∀ i, metric r v q i timeAxis = axialCovector i
  null : metric r v q timeAxis timeAxis = 0
  connection : ∀ i, gammaTT r v q i = κ * timeVector i

/-- The constant generator a∂t contributes two factors of a to its acceleration.
In particular a = −1 reverses the sign of the nonaffinity. -/
theorem HorizonAt.rescale {r v : ℝ → ℝ} {q : Axis → ℝ} {κ : ℝ}
    (h : HorizonAt r v q κ) (a : ℝ) (i : Axis) :
    a ^ 2 * gammaTT r v q i = (a * κ) * (a * timeVector i) := by
  rw [h.connection]
  ring

theorem HorizonAt.reverse {r v : ℝ → ℝ} {q : Axis → ℝ} {κ : ℝ}
    (h : HorizonAt r v q κ) (i : Axis) :
    gammaTT r v q i = (-κ) * (-timeVector i) := by
  simpa only [neg_sq, one_pow, one_mul, neg_one_mul] using h.rescale (-1) i

/-- Transfer the longitudinal horizon equation at a sonic crossing to the spherical chart. -/
theorem horizon (r v : ℝ → ℝ) (q : Axis → ℝ) (κ : ℝ) (hq : Regular r q)
    (hz : q axialAxis = 0) (hv : v 0 = -1) (hd : HasDerivAt v κ 0)
    (hr : DifferentiableAt ℝ r 0) :
    HorizonAt r v q κ := by
  have h := local_horizon 1 one_ne_zero (fun z _ ↦ v z) (fun _ _ ↦ 1) (fun _ ↦ κ)
    (fun _ ↦ zero_lt_one) (fun _ ↦ hv) (fun _ ↦ hd) (fun _ ↦ differentiableAt_const _)
  have hn (i : Axis) : metric r v q i timeAxis = axialCovector i := by
    have hi := h.normal q hz i
    cases i <;> simpa [metric, stationaryMetric, liftMetric, timeAxis] using hi
  have hdiff (i j : Axis) : DifferentiableAt ℝ (fun x ↦ metric r v x i j) q := by
    have hvq : DifferentiableAt ℝ v (q axialAxis) := hz.symm ▸ hd.differentiableAt
    have hrq : DifferentiableAt ℝ r (q axialAxis) := hz.symm ▸ hr
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        fin_cases i <;> fin_cases j <;> simp [metric, acousticMetric] <;> fun_prop
      | inr j => simp [metric]
    | inr i =>
      cases j with
      | inl j => simp [metric]
      | inr j =>
        fin_cases i <;> fin_cases j <;> simp [metric] <;> fun_prop
  refine ⟨hq, hz, hdiff, metric_inverse r v q hq, hn, ?_, ?_⟩
  · rw [hn]
    simp [axialCovector, timeAxis, axialAxis]
  · intro i
    rw [gammaTT_eq]
    exact h.connection q hz i

/-- Ingoing flow in z = r − 2M. -/
theorem schwarzschild (M : ℝ) (hM : 0 < M) (q : Axis → ℝ) (hz : q axialAxis = 0)
    (hs : Real.sin (q transverseAxis) ≠ 0) :
    HorizonAt (fun z ↦ z + schwarzschildHorizonRadius M)
      (fun z ↦ -Real.sqrt (2 * M / (z + schwarzschildHorizonRadius M))) q
      (schwarzschildKappa M) := by
  unfold schwarzschildHorizonRadius schwarzschildKappa
  have hm : 2 * M ≠ 0 := by positivity
  apply horizon _ _ _ _ ⟨by rw [hz, zero_add]; positivity, hs⟩ hz
  · simp [hm]
  · have ht := ((hasDerivAt_const (0 : ℝ) (2 * M)).div
      ((hasDerivAt_id' (0 : ℝ)).add_const (2 * M)) (by simpa using hm))
    have hd := (ht.sqrt (by simp [hm])).neg
    convert hd using 1
    simp [hm]
    field_simp
    ring
  · fun_prop

/-- Outward physical velocity +Hr becomes −Hr in z = 1/H − r. -/
theorem deSitter (H : ℝ) (hH : 0 < H) (q : Axis → ℝ) (hz : q axialAxis = 0)
    (hs : Real.sin (q transverseAxis) ≠ 0) :
    HorizonAt (fun z ↦ deSitterHubbleRadius H - z)
      (fun z ↦ -H * (deSitterHubbleRadius H - z)) q (deSitterKappa H) := by
  unfold deSitterHubbleRadius deSitterKappa
  apply horizon _ _ _ _ ⟨by rw [hz, sub_zero]; positivity, hs⟩ hz
  · rw [sub_zero]
    field_simp
  · simpa using (((hasDerivAt_id' (0 : ℝ)).const_sub (1 / H)).const_mul (-H))
  · fun_prop

end

end SKEFTHawking.SphericalStationaryHorizon
