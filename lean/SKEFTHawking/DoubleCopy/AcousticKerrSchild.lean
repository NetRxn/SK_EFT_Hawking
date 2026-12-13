import SKEFTHawking.DoubleCopy.AcousticMaxwellAlignment
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The sourced acoustic Kerr–Schild example

Coordinate order is `(v, r, φ, z)` with signature `(-,+,+,+)`. The only
variable in the metric entries is the radius. The proof uses local coordinate
differentials and the corresponding ordinary real radial derivatives.
-/

noncomputable section

open scoped Matrix Topology
open Filter


namespace SKEFTHawking.DoubleCopy.AcousticKerrSchild

abbrev Components := Matrix (Fin 4) (Fin 4) ℝ

/-- Ingoing metric with time-time entry `u` and fixed azimuthal shift. -/
def metric (b r u : ℝ) : Components :=
  ![![u, 1, -b, 0], ![1, 0, 0, 0], ![-b, 0, r ^ 2, 0], ![0, 0, 0, 1]]

def lapse (b r u : ℝ) : ℝ := b ^ 2 / r ^ 2 - u

def inverse (b r u : ℝ) : Components :=
  ![![0, 1, 0, 0], ![1, lapse b r u, b / r ^ 2, 0],
    ![0, b / r ^ 2, 1 / r ^ 2, 0], ![0, 0, 0, 1]]

theorem metric_mul_inverse (b r u : ℝ) (hr : 0 < r) :
    metric b r u * inverse b r u = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [metric, inverse, lapse, ↓Matrix.mul_apply,
      Fin.sum_univ_four] <;> field_simp [hr.ne'] <;> ring

theorem inverse_mul_metric (b r u : ℝ) (hr : 0 < r) :
    inverse b r u * metric b r u = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [metric, inverse, lapse, ↓Matrix.mul_apply,
      Fin.sum_univ_four] <;> field_simp [hr.ne'] <;> ring

/-- Amplitude of the rank-one metric update and the gauge potential. -/
def profile (q r : ℝ) : ℝ := q / r ^ 2

def acousticTime (q r : ℝ) : ℝ := -1 + profile q r

def k : Fin 4 → ℝ := ![1, 0, 0, 0]

theorem kerrSchild_split (b q r : ℝ) (i j : Fin 4) :
    metric b r (acousticTime q r) i j = metric b r (-1) i j + profile q r * k i * k j := by
  fin_cases i <;> fin_cases j <;> simp [metric, acousticTime, k]

/-- In either metric `k = dv` raises to the coordinate radial vector. -/
theorem raised_k (b r u : ℝ) : inverse b r u *ᵥ k = ![0, 1, 0, 0] := by
  funext i
  fin_cases i <;> simp [inverse, k, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Jacobian from the normalized lab chart `(τ,r,θ,z)` into the ingoing chart. -/
def ingoingJacobian (a b r : ℝ) : Components :=
  ![![1, (1 - a / r)⁻¹, 0, 0], ![0, 1, 0, 0],
    ![0, (b / r ^ 2) * (1 - a / r)⁻¹, 1, 0], ![0, 0, 0, 1]]

private def minkowski : Components := Matrix.diagonal ![-1, 1, 1, 1]

/-- Pullback of the ingoing metric is the original acoustic lab coframe metric. -/
theorem lab_pullback (a b r : ℝ) (hr : 0 < r) (ha : r ≠ a) :
    let L := ingoingJacobian a b r
    let E := AcousticMaxwellAlignment.coframeMatrix 1 a b r
    L.transpose * metric b r (acousticTime (a ^ 2 + b ^ 2) r) * L =
      E.transpose * minkowski * E := by
  have hShift : 1 - a / r ≠ 0 := by
    intro h
    apply ha
    field_simp [hr.ne'] at h
    linarith
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [↓Matrix.mul_apply, ↓Matrix.transpose_apply, Fin.sum_univ_four,
      metric, acousticTime, profile, ingoingJacobian, minkowski,
      AcousticMaxwellAlignment.coframeMatrix] <;>
    field_simp [hr.ne', hShift, sub_ne_zero.mpr ha] <;> ring

/-- Jacobian into inertial cylindrical coordinates `(T,R,φ₀,z)`.
Here `R = √(r²+b²)`. -/
def flatJacobian (b r R : ℝ) : Components :=
  ![![1, -1, b, 0], ![0, r / R, 0, 0],
    ![0, -b / R ^ 2, 1, 0], ![0, 0, 0, 1]]

/-- Pullback of the inertial cylindrical metric gives the proposed flat reference. -/
theorem flat_pullback (b r R : ℝ) (hr : 0 < r) (hR : R ^ 2 = r ^ 2 + b ^ 2) :
    let L := flatJacobian b r R
    L.transpose * Matrix.diagonal ![-1, 1, R ^ 2, 1] * L = metric b r (-1) := by
  have hne : R ≠ 0 := by
    intro h
    rw [h] at hR
    nlinarith
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [↓Matrix.mul_apply, ↓Matrix.transpose_apply, Fin.sum_univ_four,
      flatJacobian, metric] <;>
    field_simp [hne] <;> nlinarith only [hR]

/-- Stationary radial partial derivatives in the coordinates `(v,r,φ,z)`. -/
def radialPartial (g : ℝ → ℝ) (i : Fin 4) (r : ℝ) : ℝ :=
  if i = 1 then deriv g r else 0

private def metricSlope (r du : ℝ) : Components := Matrix.diagonal ![du, 0, 2 * r, 0]

private theorem metric_hasDerivAt (u : ℝ → ℝ) (b r du : ℝ) (hu : HasDerivAt u du r)
    (i j : Fin 4) :
    HasDerivAt (fun x => metric b x (u x) i j) (metricSlope r du i j) r := by
  have hh : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa [Pi.pow_def] using (hasDerivAt_id r).pow 2
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [metric, metricSlope] <;>
    first | exact hu | exact hh | exact hasDerivAt_const _ _

/-- Levi-Civita coefficients from the coordinate metric and its actual partials. -/
def gamma (b : ℝ) (u : ℝ → ℝ) (r : ℝ) (i : Fin 4) : Components :=
  fun a j => (∑ m : Fin 4, inverse b r (u r) a m *
    (radialPartial (fun x => metric b x (u x) m j) i r +
     radialPartial (fun x => metric b x (u x) m i) j r -
     radialPartial (fun x => metric b x (u x) i j) m r)) / 2

private def gammaTable (b r u du : ℝ) (i : Fin 4) : Components :=
  ![![![-du / 2, 0, 0, 0], ![-lapse b r u * du / 2, du / 2, 0, 0],
      ![-b * du / (2 * r ^ 2), 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![du / 2, 0, b / r, 0],
      ![0, 0, 1 / r, 0], ![0, 0, 0, 0]],
    ![![0, 0, -r, 0], ![0, b / r, -r * lapse b r u, 0],
      ![0, 1 / r, -b / r, 0], ![0, 0, 0, 0]],
    0] i

private theorem gamma_eq (b : ℝ) (u : ℝ → ℝ) (r du : ℝ) (hr : 0 < r)
    (hu : HasDerivAt u du r) (i : Fin 4) : gamma b u r i = gammaTable b r (u r) du i := by
  have h (j k : Fin 4) := (metric_hasDerivAt u b r du hu j k).deriv
  ext a j
  simp only [gamma, radialPartial, h]
  fin_cases i <;> fin_cases a <;> fin_cases j <;>
    simp (config := { decide := true }) [gammaTable, inverse, metricSlope, Fin.sum_univ_four] <;>
    field_simp [hr.ne']

/-- The raised Kerr–Schild generator has zero covariant acceleration. -/
theorem affine_radial_generator (b : ℝ) (u : ℝ → ℝ) (r du : ℝ) (hr : 0 < r)
    (hu : HasDerivAt u du r) (i : Fin 4) : gamma b u r 1 i 1 = 0 := by
  rw [gamma_eq b u r du hr hu]
  fin_cases i <;> rfl

private theorem derivative_congr {f g : ℝ → ℝ} {df dg r : ℝ}
    (h : HasDerivAt f df r) (hf : ∀ x, f x = g x) (hd : df = dg) :
    HasDerivAt g dg r := by
  rw [← funext hf, ← hd]
  exact h

private theorem invPow_hasDerivAt (n : ℕ) (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => 1 / x ^ n) (-(n : ℝ) / r ^ (n + 1)) r := by
  cases n with
  | zero => simpa using hasDerivAt_const r (1 : ℝ)
  | succ n =>
    have h : HasDerivAt (fun x : ℝ => x ^ (n + 1)) ((n + 1 : ℕ) * r ^ n) r := by
      simpa [Pi.pow_def] using (hasDerivAt_id r).pow (n + 1)
    refine derivative_congr (h.fun_inv (pow_ne_zero _ hr)) (fun x => by simp [one_div]) ?_
    push_cast
    rw [pow_succ r (n + 1), pow_succ r n]
    field_simp [hr, pow_ne_zero n hr]

private theorem profile_hasDerivAt (q r : ℝ) (hr : 0 < r) :
    HasDerivAt (profile q) (-2 * q / r ^ 3) r := by
  refine derivative_congr ((invPow_hasDerivAt 2 r hr.ne').const_mul q) (fun x => ?_) ?_
  · simp [profile, div_eq_mul_inv]
  · push_cast
    ring

private theorem profileSlope_hasDerivAt (q r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun x => -2 * q / x ^ 3) (6 * q / r ^ 4) r := by
  refine derivative_congr ((invPow_hasDerivAt 3 r hr.ne').const_mul (-2 * q)) (fun x => ?_) ?_
  · simp [div_eq_mul_inv]
  · push_cast
    ring

private theorem acousticTime_hasDerivAt (q r : ℝ) (hr : 0 < r) :
    HasDerivAt (acousticTime q) (-2 * q / r ^ 3) r :=
  (profile_hasDerivAt q r hr).const_add (-1)

private theorem lapse_hasDerivAt (b r d : ℝ) (u : ℝ → ℝ) (hr : 0 < r)
    (hu : HasDerivAt u d r) :
    HasDerivAt (fun x => lapse b x (u x)) (-2 * b ^ 2 / r ^ 3 - d) r :=
  (profile_hasDerivAt (b ^ 2) r hr).sub hu

private def gammaSlopeTable (b r u d dd : ℝ) (i : Fin 4) : Components :=
  let f := lapse b r u
  let df := -2 * b ^ 2 / r ^ 3 - d
  ![![![-dd / 2, 0, 0, 0], ![(-df * d - f * dd) / 2, dd / 2, 0, 0],
      ![-(b * dd / r ^ 2 - 2 * b * d / r ^ 3) / 2, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![dd / 2, 0, -b / r ^ 2, 0],
      ![0, 0, -1 / r ^ 2, 0], ![0, 0, 0, 0]],
    ![![0, 0, -1, 0], ![0, -b / r ^ 2, -f - r * df, 0],
      ![0, -1 / r ^ 2, b / r ^ 2, 0], ![0, 0, 0, 0]],
    0] i

private theorem gamma_hasDerivAt (b r dd : ℝ) (u du : ℝ → ℝ) (hr : 0 < r)
    (hu : ∀ x > 0, HasDerivAt u (du x) x) (hdu : HasDerivAt du dd r)
    (i a j : Fin 4) :
    HasDerivAt (fun x => gamma b u x i a j) (gammaSlopeTable b r (u r) (du r) dd i a j) r := by
  refine HasDerivAt.congr_of_eventuallyEq
    (f := fun x => gammaTable b x (u x) (du x) i a j) ?_ ?_
  · have hf := lapse_hasDerivAt b r (du r) u hr (hu r hr)
    have hInvSq := invPow_hasDerivAt 2 r hr.ne'
    have hInv : HasDerivAt (fun x : ℝ => 1 / x) (-1 / r ^ 2) r := by
      simpa using invPow_hasDerivAt 1 r hr.ne'
    have hUpper : HasDerivAt (fun x => -(b * du x) / (2 * x ^ 2))
        (-(b * dd / r ^ 2 - 2 * b * du r / r ^ 3) / 2) r := by
      refine derivative_congr (((hdu.const_mul (-b)).mul hInvSq).div_const 2)
        (fun x => ?_) ?_
      · dsimp
        ring
      · push_cast
        ring
    have hLower : HasDerivAt (fun x => -(lapse b x (u x) * du x) / 2)
        ((-(-2 * b ^ 2 / r ^ 3 - du r) * du r - lapse b r (u r) * dd) / 2) r := by
      refine derivative_congr ((hf.neg.mul hdu).div_const 2) (fun x => ?_) ?_
      · dsimp
        ring
      · simp only [Pi.neg_apply]
        ring
    have hb : HasDerivAt (fun x => b / x) (-b / r ^ 2) r := by
      refine derivative_congr (hInv.const_mul b) (fun x => ?_) ?_
      · ring
      · ring
    have hnb : HasDerivAt (fun x => -b / x) (b / r ^ 2) r := by
      refine derivative_congr hb.neg (fun x => by simp [Pi.neg_apply, neg_div]) (by ring)
    have hfRad : HasDerivAt (fun x => -(x * lapse b x (u x)))
        (-lapse b r (u r) - r * (-2 * b ^ 2 / r ^ 3 - du r)) r := by
      refine derivative_congr ((hasDerivAt_id r).neg.mul hf) (fun x => ?_) ?_
      · dsimp
        ring
      · dsimp
        ring
    fin_cases i <;> fin_cases a <;> fin_cases j <;>
      simp [gammaTable, gammaSlopeTable] <;>
      first
      | exact hasDerivAt_const _ _
      | simpa using hUpper
      | simpa using hLower
      | simpa using hb
      | simpa using hnb
      | simpa using hfRad
      | exact hdu.div_const 2
      | exact hdu.neg.div_const 2
      | exact (hasDerivAt_id r).neg
      | simpa using hInv
  · filter_upwards [Ioi_mem_nhds hr] with x hx
    rw [gamma_eq b u x (du x) hx (hu x hx)]

/-- Curvature sign is `∂ᵢ Γⱼ − ∂ⱼ Γᵢ + ΓᵢΓⱼ − ΓⱼΓᵢ`. -/
def coordinateRiemann (b : ℝ) (u : ℝ → ℝ) (r : ℝ) (a k i j : Fin 4) : ℝ :=
  radialPartial (fun x => gamma b u x j a k) i r -
  radialPartial (fun x => gamma b u x i a k) j r +
  ((gamma b u r i * gamma b u r j) a k - (gamma b u r j * gamma b u r i) a k)

def ricci (b : ℝ) (u : ℝ → ℝ) (r : ℝ) : Components :=
  fun k j => ∑ a : Fin 4, coordinateRiemann b u r a k a j

def mixedRicci (b : ℝ) (u : ℝ → ℝ) (r : ℝ) : Components :=
  inverse b r (u r) * ricci b u r

private def curvatureTable (b r u du ddu : ℝ) (a k i j : Fin 4) : ℝ :=
  let G := gammaTable b r u du
  let D := gammaSlopeTable b r u du ddu
  (if i = 1 then D j a k else 0) - (if j = 1 then D i a k else 0) +
    ((G i * G j) a k - (G j * G i) a k)

private theorem coordinateRiemann_eq (b r dd : ℝ) (u du : ℝ → ℝ) (hr : 0 < r)
    (hu : ∀ x > 0, HasDerivAt u (du x) x) (hdu : HasDerivAt du dd r)
    (a k i j : Fin 4) :
    coordinateRiemann b u r a k i j = curvatureTable b r (u r) (du r) dd a k i j := by
  have hD (a k i : Fin 4) := (gamma_hasDerivAt b r dd u du hr hu hdu i a k).deriv
  simp only [coordinateRiemann, curvatureTable, radialPartial, hD, gamma_eq b u r (du r) hr (hu r hr)]

/-- Every lower Ricci component is computed from the two radial derivatives of `u`. -/
theorem ricci_eq (b r dd : ℝ) (u du : ℝ → ℝ) (hr : 0 < r)
    (hu : ∀ x > 0, HasDerivAt u (du x) x) (hdu : HasDerivAt du dd r) :
    ricci b u r =
      let d := du r
      let f := lapse b r (u r)
      let p := (dd + d / r) / 2
      ![![-f * p + b ^ 2 * d / r ^ 3, p, -b * d / r, 0],
        ![p, 0, 0, 0], ![-b * d / r, 0, r * d, 0], ![0, 0, 0, 0]] := by
  ext k j
  simp only [ricci, coordinateRiemann_eq b r dd u du hr hu hdu]
  fin_cases k <;> fin_cases j <;>
    simp (config := { decide := true }) [curvatureTable, gammaTable, gammaSlopeTable,
      ↓Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [hr.ne'] <;> ring

theorem acoustic_mixedRicci (b q r : ℝ) (hr : 0 < r) :
    mixedRicci b (acousticTime q) r =
      let p := 2 * q / r ^ 4
      ![![p, 0, 0, 0], ![0, p, 0, 0], ![4 * b * q / r ^ 6, 0, -p, 0], ![0, 0, 0, 0]] := by
  ext i j
  simp only [mixedRicci, Matrix.mul_apply]
  rw [ricci_eq b r _ _ _ hr (acousticTime_hasDerivAt q) (profileSlope_hasDerivAt q r hr)]
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [inverse, Fin.sum_univ_four] <;>
    field_simp [hr.ne'] <;> ring

private theorem flatTime_hasDerivAt (r : ℝ) :
    HasDerivAt (fun _ : ℝ => (-1 : ℝ)) 0 r :=
  hasDerivAt_const r (-1)

/-- Positive-radius background curvature vanishes in every coordinate component. -/
theorem background_flat (b r : ℝ) (hr : 0 < r) (a k i j : Fin 4) :
    coordinateRiemann b (fun _ => -1) r a k i j = 0 := by
  rw [coordinateRiemann_eq b r 0 _ (fun _ => 0) hr (fun x _ => flatTime_hasDerivAt x)
    (hasDerivAt_const r 0)]
  have h12 : curvatureTable b r (-1) 0 0 a k 1 2 = 0 := by
    fin_cases a <;> fin_cases k <;>
      simp (config := { decide := true }) [curvatureTable, gammaTable, gammaSlopeTable,
        ↓Matrix.mul_apply, Fin.sum_univ_four, lapse] <;>
      field_simp [hr.ne'] <;> ring
  have h21 : curvatureTable b r (-1) 0 0 a k 2 1 = 0 := by
    calc
      _ = -curvatureTable b r (-1) 0 0 a k 1 2 := by
        simp only [curvatureTable]
        ring
      _ = 0 := by rw [h12, neg_zero]
  have G0 : gammaTable b r (-1) 0 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gammaTable]
  have D0 : gammaSlopeTable b r (-1) 0 0 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gammaSlopeTable]
  have G3 : gammaTable b r (-1) 0 3 = 0 := rfl
  have D3 : gammaSlopeTable b r (-1) 0 0 3 = 0 := rfl
  fin_cases i <;> fin_cases j <;>
    first | exact h12 | exact h21
          | simp (config := { decide := true }) [curvatureTable, G0, G3, D0, D3]

/-- The field of the metric-fixed potential `H dv`, computed as `d(H dv)`. -/
def fieldStrength (q r : ℝ) : Components :=
  fun i j => radialPartial (fun x => profile q x * k j) i r -
             radialPartial (fun x => profile q x * k i) j r

def raisedField (b q r : ℝ) : Components :=
  inverse b r (-1) * fieldStrength q r * (inverse b r (-1)).transpose

private theorem fieldStrength_eq (q r : ℝ) (hr : 0 < r) :
    fieldStrength q r =
      let d := -2 * q / r ^ 3
      ![![0, -d, 0, 0], ![d, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] := by
  have hd (i : Fin 4) := ((profile_hasDerivAt q r hr).mul_const (k i)).deriv
  ext i j
  simp only [fieldStrength, radialPartial, hd]
  fin_cases i <;> fin_cases j <;> simp [k]

private def fieldTable (b q r : ℝ) : Components :=
  let d := -2 * q / r ^ 3
  let w := -2 * b * q / r ^ 5
  ![![0, d, 0, 0], ![-d, 0, -w, 0], ![0, w, 0, 0], ![0, 0, 0, 0]]

private theorem raisedField_eq (b q r : ℝ) (hr : 0 < r) :
    raisedField b q r = fieldTable b q r := by
  ext i j
  simp only [raisedField, Matrix.mul_apply, Matrix.transpose_apply]
  rw [fieldStrength_eq q r hr]
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [inverse, fieldTable, Fin.sum_univ_four]
  all_goals field_simp [hr.ne']
  ring

/-- Maxwell current `∇ⱼ Fʲⁱ` using the connection of the flat background. -/
def current (b q r : ℝ) (i : Fin 4) : ℝ :=
  ∑ j : Fin 4, (radialPartial (fun x => raisedField b q x j i) j r +
    ∑ m : Fin 4, (gamma b (fun _ => -1) r j j m * raisedField b q r m i +
      gamma b (fun _ => -1) r j i m * raisedField b q r j m))

theorem current_eq (b q r : ℝ) (hr : 0 < r) (i : Fin 4) :
    current b q r i = ![-4 * q / r ^ 4, 0, -8 * b * q / r ^ 6, 0] i := by
  have hD (j : Fin 4) :
      deriv (fun x => raisedField b q x 1 j) r =
        ![-6 * q / r ^ 4, 0, -10 * b * q / r ^ 6, 0] j := by
    have he : (fun x => raisedField b q x 1 j) =ᶠ[nhds r] (fun x => fieldTable b q x 1 j) := by
      filter_upwards [Ioi_mem_nhds hr] with x hx
      rw [raisedField_eq b q x hx]
    rw [he.deriv_eq]
    have hφ : HasDerivAt (fun x : ℝ => -(-2 * b * q / x ^ 5))
        (-10 * b * q / r ^ 6) r := by
      refine derivative_congr (((invPow_hasDerivAt 5 r hr.ne').const_mul (-2 * b * q)).neg)
        (fun x => by simp [Pi.neg_apply]; ring) ?_
      push_cast
      ring
    fin_cases j <;> simp [fieldTable]
    · have h := (profileSlope_hasDerivAt q r hr).deriv
      simp only [neg_mul] at h
      rw [h]
      ring
    · simpa using hφ.deriv
  simp only [current, Fin.sum_univ_four, radialPartial, raisedField_eq b q r hr,
    gamma_eq b _ r 0 hr (flatTime_hasDerivAt r)]
  fin_cases i <;>
    simp (config := { decide := true }) [hD, gammaTable, fieldTable] <;>
    field_simp [hr.ne'] <;> ring

/-- All four components use the same stationary generator `∂v`. -/
theorem sourced_copy (b q r : ℝ) (hr : 0 < r) (i : Fin 4) :
    current b q r i = -2 * mixedRicci b (acousticTime q) r i 0 := by
  rw [current_eq b q r hr, acoustic_mixedRicci b q r hr]
  fin_cases i <;> simp <;> ring

/-- Trace of the acoustic Ricci tensor. -/
theorem ricci_scalar (b q r : ℝ) (hr : 0 < r) :
    Matrix.trace (mixedRicci b (acousticTime q) r) = 2 * q / r ^ 4 := by
  rw [acoustic_mixedRicci b q r hr]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four]

private def scalarGradient (b q r : ℝ) (i : Fin 4) : ℝ :=
  ∑ j : Fin 4, inverse b r (-1) i j * radialPartial (profile q) j r

/-- Covariant divergence of the background gradient of the zeroth-copy scalar. -/
def boxProfile (b q r : ℝ) : ℝ :=
  ∑ j : Fin 4, (radialPartial (fun x => scalarGradient b q x j) j r +
    ∑ m : Fin 4, gamma b (fun _ => -1) r j j m * scalarGradient b q r m)

private theorem scalarGradient_eq (b q r : ℝ) (hr : 0 < r) (i : Fin 4) :
    scalarGradient b q r i = inverse b r (-1) i 1 * (-2 * q / r ^ 3) := by
  simp (config := { decide := true }) [scalarGradient, radialPartial,
    (profile_hasDerivAt q r hr).deriv]

theorem boxProfile_eq (b q r : ℝ) (hr : 0 < r) :
    boxProfile b q r = 4 * q / r ^ 4 + 8 * b ^ 2 * q / r ^ 6 := by
  have hD : deriv (fun x => scalarGradient b q x 1) r =
      (1 + b ^ 2 / r ^ 2) * (6 * q / r ^ 4) +
        (-2 * b ^ 2 / r ^ 3) * (-2 * q / r ^ 3) := by
    have h := ((profile_hasDerivAt (b ^ 2) r hr).add_const 1).mul
      (profileSlope_hasDerivAt q r hr)
    have h' : HasDerivAt (fun x => (1 + b ^ 2 / x ^ 2) * (-2 * q / x ^ 3))
        ((1 + b ^ 2 / r ^ 2) * (6 * q / r ^ 4) +
          (-2 * b ^ 2 / r ^ 3) * (-2 * q / r ^ 3)) r := by
      refine derivative_congr h (fun x => ?_) ?_
      · simp [profile, add_comm]
      · simp only [profile]
        ring
    refine (h'.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds hr] with x hx
    rw [scalarGradient_eq b q x hx 1]
    simp [inverse, lapse, add_comm]
  simp (config := { decide := true }) [boxProfile, Fin.sum_univ_four, radialPartial, hD,
    scalarGradient_eq b q r hr, gamma_eq b _ r 0 hr (flatTime_hasDerivAt r),
    gammaTable, inverse, lapse]
  field_simp [hr.ne']
  ring

/-- The scalar source is minus the time component in the same inertial pullback. -/
theorem scalar_source (b q r R : ℝ) (hr : 0 < r) :
    boxProfile b q r = -((flatJacobian b r R) *ᵥ current b q r) 0 := by
  simp [boxProfile_eq b q r hr, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    flatJacobian, current_eq b q r hr]
  ring

/-! ## Controls on the choice of background and the periodic exterior -/

/-- Angular Ricci for an arbitrary radial lapse in the fixed ingoing ansatz. -/
theorem background_ricci_angular (b r fdd : ℝ) (f fd : ℝ → ℝ) (hr : 0 < r)
    (hf : ∀ x > 0, HasDerivAt f (fd x) x) (hfd : HasDerivAt fd fdd r) :
    ricci b (fun x => b ^ 2 / x ^ 2 - f x) r 2 2 =
      -r * fd r - 2 * b ^ 2 / r ^ 2 := by
  have hu (x : ℝ) (hx : 0 < x) :=
    (profile_hasDerivAt (b ^ 2) x hx).sub (hf x hx)
  have hdu := (profileSlope_hasDerivAt (b ^ 2) r hr).sub hfd
  change ricci b (profile (b ^ 2) - f) r 2 2 = _
  rw [ricci_eq b r _ _ _ hr hu hdu]
  simp
  field_simp [hr.ne']
  ring

/-- Within the fixed ansatz, vanishing angular Ricci forces the time-time entry
to be constant on the exterior. Its asymptotic normalization fixes the constant. -/
theorem unique_normalized_background (b r₀ : ℝ) (hr₀ : 0 ≤ r₀)
    (u du : ℝ → ℝ) (hu : ∀ x > 0, HasDerivAt u (du x) x)
    (hdu : ∀ x > r₀, DifferentiableAt ℝ du x)
    (hRic : ∀ x > r₀, ricci b u x 2 2 = 0)
    (hLimit : Tendsto u atTop (𝓝 (-1))) :
    ∀ r > r₀, lapse b r (u r) = 1 + b ^ 2 / r ^ 2 := by
  have hd : (Set.Ioi r₀).EqOn (deriv u) 0 := by
    intro x hx
    have hxr : r₀ < x := hx
    have hx' := lt_of_le_of_lt hr₀ hxr
    have hR := hRic x hxr
    rw [ricci_eq b x _ u du hx' hu (hdu x hxr).hasDerivAt] at hR
    have hi : x * du x = 0 := hR
    rw [(hu x hx').deriv]
    exact (mul_eq_zero.mp hi).resolve_left hx'.ne'
  have hDiff : DifferentiableOn ℝ u (Set.Ioi r₀) :=
    fun x hx => (hu x (lt_of_le_of_lt hr₀ hx)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc⟩ :=
    isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi r₀).isPreconnected hDiff hd
  have hEq : u =ᶠ[atTop] (fun _ => c) := by
    filter_upwards [eventually_gt_atTop r₀] with x hx
    exact hc x hx
  have hc' : c = -1 := tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hLimit hEq.symm
  intro r hr
  rw [lapse, hc r hr, hc']
  ring

/-- The single-valued exterior time `t₀ = T - bφ₀` has a timelike gradient. -/
theorem exterior_time_gradient (b r R : ℝ) (hr : 0 < r) (hR : R ^ 2 = r ^ 2 + b ^ 2) :
    let dt₀ : Fin 4 → ℝ := ![1, 0, -b, 0]
    let inertialInverse : Components := Matrix.diagonal ![-1, 1, 1 / R ^ 2, 1]
    dotProduct dt₀ (inertialInverse *ᵥ dt₀) = -(r ^ 2 / R ^ 2) ∧
      -(r ^ 2 / R ^ 2) < 0 := by
  have hne : R ≠ 0 := by
    intro h
    rw [h] at hR
    nlinarith
  constructor
  · simp (config := { decide := true }) [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    field_simp [hne]
    nlinarith only [hR]
  · exact neg_lt_zero.mpr (div_pos (sq_pos_of_pos hr) (sq_pos_of_ne_zero hne))

/-- Re-expressing the fixed-`t₀` phase in inertial coordinates shifts its angular index. -/
theorem inertial_phase (b ν T φ₀ : ℝ) (m : ℤ) :
    -ν * (T - b * φ₀) + m * φ₀ = -ν * T + (m + b * ν) * φ₀ := by ring

/-- The phase increment along the helical angular identification is `2πm`. -/
theorem helical_phase_increment (b ν T φ₀ : ℝ) (m : ℤ) :
    (-ν * (T + 2 * Real.pi * b) + (m + b * ν) * (φ₀ + 2 * Real.pi)) -
      (-ν * T + (m + b * ν) * φ₀) = 2 * Real.pi * m := by ring

/-- Nonzero flow retains the fixed no-flow lab-chart rank-one obstruction of #222. -/
theorem lab_no_rank_one (a b r : ℝ) (hr : 0 < r) (hFlow : a ≠ 0 ∨ b ≠ 0) :
    let E := AcousticMaxwellAlignment.coframeMatrix 1 a b r
    let Δ := E.transpose * minkowski * E - Matrix.diagonal ![-1, 1, r ^ 2, 1]
    ¬ ∃ (H : ℝ) (l : Fin 4 → ℝ), ∀ i j, Δ i j = H * l i * l j := by
  intro E Δ ⟨H, l, hl⟩
  have hm (i : Fin 4) : Δ 0 0 * Δ i i - Δ 0 i * Δ i 0 = 0 := by
    rw [hl 0 0, hl i i, hl 0 i, hl i 0]
    ring
  have ha := hm 1
  have hb := hm 2
  simp only [Δ, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply] at ha hb
  simp (config := { decide := true }) [E, Fin.sum_univ_four, minkowski,
    AcousticMaxwellAlignment.coframeMatrix] at ha hb
  rcases hFlow with h | h
  · exact h (ha.resolve_right hr.ne')
  · have hb' : b ^ 2 = 0 := by
      field_simp [hr.ne'] at hb
      nlinarith only [hb]
    exact (pow_ne_zero 2 h) hb'

/-- Positive amplitude forces actual Maxwell and scalar sources. -/
theorem sources_nonzero (b q r : ℝ) (hr : 0 < r) (hq : 0 < q) :
    current b q r 0 < 0 ∧ 0 < boxProfile b q r := by
  rw [current_eq b q r hr, boxProfile_eq b q r hr]
  constructor
  · change -4 * q / r ^ 4 < 0
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hq) (pow_pos hr _)
  · positivity


/-! ## Cotton tensor of the z-independent quotient

The z direction is an orthogonal constant product factor. The quotient uses
indices `(v,r,φ)` and the actual metric, inverse, connection and curvature above.
The Schouten coefficient is `1/4`, appropriate to dimension three.
-/

abbrev QuotientComponents := Matrix (Fin 3) (Fin 3) ℝ

private def liftIndex (i : Fin 3) : Fin 4 := i.castAdd 1

/-- The constant z product factor has zero connection coefficients. -/
theorem gamma_upper_z (b : ℝ) (u : ℝ → ℝ) (r : ℝ) (i j : Fin 4) :
    gamma b u r i 3 j = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [gamma, inverse, metric, radialPartial, Fin.sum_univ_four]

private theorem curvature_upper_z (b : ℝ) (u : ℝ → ℝ) (r : ℝ) (k i j : Fin 4) :
    coordinateRiemann b u r 3 k i j = 0 := by
  simp [coordinateRiemann, gamma_upper_z, radialPartial, Matrix.mul_apply]

/-- The restricted connection is computed from the quotient metric and inverse,
with its own three-direction Christoffel sum. -/
theorem quotient_connection (b : ℝ) (u : ℝ → ℝ) (r : ℝ) (i a j : Fin 3) :
    gamma b u r (liftIndex i) (liftIndex a) (liftIndex j) =
      (∑ m : Fin 3, inverse b r (u r) (liftIndex a) (liftIndex m) *
        (radialPartial (fun x ↦ metric b x (u x) (liftIndex m) (liftIndex j))
          (liftIndex i) r +
         radialPartial (fun x ↦ metric b x (u x) (liftIndex m) (liftIndex i))
          (liftIndex j) r -
         radialPartial (fun x ↦ metric b x (u x) (liftIndex i) (liftIndex j))
          (liftIndex m) r)) / 2 := by
  fin_cases a <;> simp [gamma, Fin.sum_univ_four, Fin.sum_univ_three, liftIndex, inverse]

/-- Quotient curvature uses the restricted connection and its actual derivatives. -/
theorem quotient_curvature (b : ℝ) (u : ℝ → ℝ) (r : ℝ) (a k i j : Fin 3) :
    coordinateRiemann b u r (liftIndex a) (liftIndex k) (liftIndex i) (liftIndex j) =
      radialPartial (fun x ↦ gamma b u x (liftIndex j) (liftIndex a) (liftIndex k))
        (liftIndex i) r -
      radialPartial (fun x ↦ gamma b u x (liftIndex i) (liftIndex a) (liftIndex k))
        (liftIndex j) r +
      ((∑ m : Fin 3, gamma b u r (liftIndex i) (liftIndex a) (liftIndex m) *
        gamma b u r (liftIndex j) (liftIndex m) (liftIndex k)) -
       (∑ m : Fin 3, gamma b u r (liftIndex j) (liftIndex a) (liftIndex m) *
        gamma b u r (liftIndex i) (liftIndex m) (liftIndex k))) := by
  simp [coordinateRiemann, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three,
    liftIndex, gamma_upper_z]

/-- Ricci contraction over the three quotient directions, from coordinate curvature. -/
def quotientRicci (b : ℝ) (u : ℝ → ℝ) (r : ℝ) : QuotientComponents :=
  fun i j ↦ ∑ a : Fin 3,
    coordinateRiemann b u r (liftIndex a) (liftIndex i) (liftIndex a) (liftIndex j)

private theorem quotientRicci_eq (b : ℝ) (u : ℝ → ℝ) (r : ℝ) (i j : Fin 3) :
    quotientRicci b u r i j = ricci b u r (liftIndex i) (liftIndex j) := by
  simp [quotientRicci, ricci, Fin.sum_univ_three, Fin.sum_univ_four,
    liftIndex, curvature_upper_z]

/-- Three-dimensional scalar contraction with the actual inverse metric. -/
def quotientScalar (b : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    inverse b r (u r) (liftIndex i) (liftIndex j) * quotientRicci b u r i j

/-- Schouten tensor of the quotient metric. -/
def quotientSchouten (b : ℝ) (u : ℝ → ℝ) (r : ℝ) : QuotientComponents :=
  fun i j ↦ quotientRicci b u r i j - quotientScalar b u r / 4 *
    metric b r (u r) (liftIndex i) (liftIndex j)

/-- Covariant derivative from the metric's Levi-Civita connection. -/
def quotientCovariantSchouten (b : ℝ) (u : ℝ → ℝ) (r : ℝ)
    (k i j : Fin 3) : ℝ :=
  radialPartial (fun x ↦ quotientSchouten b u x i j) (liftIndex k) r -
    (∑ m : Fin 3, gamma b u r (liftIndex k) (liftIndex m) (liftIndex i) *
      quotientSchouten b u r m j) -
    (∑ m : Fin 3, gamma b u r (liftIndex k) (liftIndex m) (liftIndex j) *
      quotientSchouten b u r i m)

/-- Convention: `C_ijk = ∇_k P_ij - ∇_j P_ik`. -/
def quotientCotton (b : ℝ) (u : ℝ → ℝ) (r : ℝ) (i j k : Fin 3) : ℝ :=
  quotientCovariantSchouten b u r k i j - quotientCovariantSchouten b u r j i k

private theorem acoustic_quotientScalar (b q r : ℝ) (hr : 0 < r) :
    quotientScalar b (acousticTime q) r = 2 * q / r ^ 4 := by
  simp only [quotientScalar, quotientRicci_eq,
    ricci_eq b r _ _ _ hr (acousticTime_hasDerivAt q) (profileSlope_hasDerivAt q r hr)]
  simp [Fin.sum_univ_three, liftIndex, inverse, lapse, acousticTime, profile]
  field_simp [hr.ne']
  ring

private theorem acoustic_schouten_radial (b q r : ℝ) (hr : 0 < r) (j : Fin 3) :
    quotientSchouten b (acousticTime q) r 1 j = if j = 0 then 3 * q / (2 * r ^ 4) else 0 := by
  rw [quotientSchouten, quotientRicci_eq, acoustic_quotientScalar b q r hr,
    ricci_eq b r _ _ _ hr (acousticTime_hasDerivAt q) (profileSlope_hasDerivAt q r hr)]
  fin_cases j <;> simp [liftIndex, metric]
  field_simp [hr.ne']
  ring

private theorem acoustic_schouten_radial_left (b q r : ℝ) (hr : 0 < r) (j : Fin 3) :
    quotientSchouten b (acousticTime q) r j 1 = if j = 0 then 3 * q / (2 * r ^ 4) else 0 := by
  rw [quotientSchouten, quotientRicci_eq, acoustic_quotientScalar b q r hr,
    ricci_eq b r _ _ _ hr (acousticTime_hasDerivAt q) (profileSlope_hasDerivAt q r hr)]
  fin_cases j <;> simp [liftIndex, metric]
  field_simp [hr.ne']
  ring

/-- The Cotton component is computed from the metric-derived Schouten and connection,
with an actual derivative on the open positive-radius domain. -/
theorem acoustic_cotton_rvr (b q r : ℝ) (hr : 0 < r) :
    quotientCotton b (acousticTime q) r 1 0 1 = -6 * q / r ^ 5 := by
  have hD : deriv (fun x ↦ quotientSchouten b (acousticTime q) x 1 0) r =
      -6 * q / r ^ 5 := by
    have h := (invPow_hasDerivAt 4 r hr.ne').const_mul (3 * q / 2)
    have h' : HasDerivAt (fun x : ℝ ↦ 3 * q / (2 * x ^ 4)) (-6 * q / r ^ 5) r := by
      refine derivative_congr h (fun x ↦ by ring) ?_
      norm_num
      ring
    refine (h'.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds hr] with x hx
    simp [acoustic_schouten_radial b q x hx]
  simp [quotientCotton, quotientCovariantSchouten, radialPartial, liftIndex,
    Fin.sum_univ_three, hD, acoustic_schouten_radial b q r hr,
    acoustic_schouten_radial_left b q r hr,
    gamma_eq b _ r _ hr (acousticTime_hasDerivAt q r hr), gammaTable]

/-- Positive Q makes the metric-derived Cotton tensor pointwise nonzero. -/
theorem acoustic_cotton_nonzero (b q r : ℝ) (hr : 0 < r) (hq : 0 < q) :
    quotientCotton b (acousticTime q) r 1 0 1 ≠ 0 := by
  rw [acoustic_cotton_rvr b q r hr]
  exact ne_of_lt (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) hq) (pow_pos hr _))

private theorem flat_schouten (b r : ℝ) (hr : 0 < r) (i j : Fin 3) :
    quotientSchouten b (fun _ ↦ -1) r i j = 0 := by
  have hR (i j : Fin 3) : quotientRicci b (fun _ ↦ -1) r i j = 0 := by
    simp [quotientRicci, background_flat b r hr]
  simp [quotientSchouten, quotientScalar, hR]

/-- Every Cotton component of the actual flat comparator vanishes. -/
theorem background_cotton_zero (b r : ℝ) (hr : 0 < r) (i j k : Fin 3) :
    quotientCotton b (fun _ ↦ -1) r i j k = 0 := by
  have hD (i j : Fin 3) :
      deriv (fun x ↦ quotientSchouten b (fun _ ↦ -1) x i j) r = 0 := by
    refine ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact flat_schouten b x hx i j
  simp [quotientCotton, quotientCovariantSchouten, radialPartial, hD, flat_schouten b r hr]


/-! ## Four-dimensional product Weyl tensor -/

/-- The constant z factor also kills either lower connection slot. -/
theorem gamma_lower_z (b : ℝ) (u : ℝ → ℝ) (r : ℝ) (i a : Fin 4) :
    gamma b u r i a 3 = 0 ∧ gamma b u r 3 a i = 0 := by
  fin_cases i <;> fin_cases a <;>
    simp [gamma, inverse, metric, radialPartial]

/-- Actual coordinate curvature vanishes whenever a slot is the product z direction. -/
theorem coordinateRiemann_z (b : ℝ) (u : ℝ → ℝ) (r : ℝ) (a k i j : Fin 4)
    (hz : a = 3 ∨ k = 3 ∨ i = 3 ∨ j = 3) :
    coordinateRiemann b u r a k i j = 0 := by
  have hL (x : ℝ) (i a : Fin 4) := (gamma_lower_z b u x i a).1
  have hI (x : ℝ) (i a : Fin 4) := (gamma_lower_z b u x i a).2
  rcases hz with h | h | h | h
  · subst a
    exact curvature_upper_z b u r k i j
  · subst k
    simp [coordinateRiemann, radialPartial, Matrix.mul_apply, hL]
  · subst i
    simp [coordinateRiemann, radialPartial, Matrix.mul_apply, hI]
  · subst j
    simp [coordinateRiemann, radialPartial, Matrix.mul_apply, hI]

/-- Lower the first index of the metric-derived coordinate Riemann tensor. -/
def lowerRiemann (b : ℝ) (u : ℝ → ℝ) (r : ℝ) (a k i j : Fin 4) : ℝ :=
  ∑ m : Fin 4, metric b r (u r) a m * coordinateRiemann b u r m k i j

/-- Four-dimensional Weyl trace subtraction in the ingoing coordinate metric.
The Ricci and scalar traces are computed from that same coordinate connection. -/
def coordinateWeyl (b : ℝ) (u : ℝ → ℝ) (r : ℝ) (a k i j : Fin 4) : ℝ :=
  lowerRiemann b u r a k i j -
    (metric b r (u r) a i * ricci b u r k j -
     metric b r (u r) a j * ricci b u r k i -
     metric b r (u r) k i * ricci b u r a j +
     metric b r (u r) k j * ricci b u r a i) / 2 +
    Matrix.trace (mixedRicci b u r) *
      (metric b r (u r) a i * metric b r (u r) k j -
       metric b r (u r) a j * metric b r (u r) k i) / 6

/-- Product trace identity for the actual 4D metric, before specifying its lapse. -/
theorem weyl_product_trace (b : ℝ) (u : ℝ → ℝ) (r : ℝ) :
    coordinateWeyl b u r 3 1 3 0 =
      -ricci b u r 1 0 / 2 + Matrix.trace (mixedRicci b u r) / 6 := by
  have hR (a k j : Fin 4) : coordinateRiemann b u r a k 3 j = 0 :=
    coordinateRiemann_z b u r a k 3 j (by simp)
  have hZ (a j : Fin 4) : coordinateRiemann b u r a 3 a j = 0 :=
    coordinateRiemann_z b u r a 3 a j (by simp)
  simp [coordinateWeyl, lowerRiemann, metric, ricci, hR, hZ]
  ring

/-- The nonzero zrzv Weyl component is bound to the certified acoustic metric. -/
theorem acoustic_weyl_zrzv (b q r : ℝ) (hr : 0 < r) :
    coordinateWeyl b (acousticTime q) r 3 1 3 0 = -2 * q / (3 * r ^ 4) := by
  have hRic : ricci b (acousticTime q) r 1 0 = 2 * q / r ^ 4 := by
    have h := congrFun (congrFun (acoustic_mixedRicci b q r hr) 0) 0
    simpa [mixedRicci, inverse, ↓Matrix.mul_apply, Fin.sum_univ_four] using h
  rw [weyl_product_trace, hRic, ricci_scalar b q r hr]
  ring

/-- Positive radius and amplitude make the 4D Weyl tensor nonzero at every point. -/
theorem acoustic_weyl_nonzero (b q r : ℝ) (hr : 0 < r) (hq : 0 < q) :
    coordinateWeyl b (acousticTime q) r 3 1 3 0 ≠ 0 := by
  rw [acoustic_weyl_zrzv b q r hr]
  exact ne_of_lt (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) hq) (by positivity))

/-- All Weyl components of the actual flat reference vanish. -/
theorem background_weyl_zero (b r : ℝ) (hr : 0 < r) (a k i j : Fin 4) :
    coordinateWeyl b (fun _ ↦ -1) r a k i j = 0 := by
  have hRic (i j : Fin 4) : ricci b (fun _ ↦ -1) r i j = 0 := by
    simp [ricci, background_flat b r hr]
  simp [coordinateWeyl, lowerRiemann, background_flat b r hr, hRic,
    mixedRicci, Matrix.mul_apply, Matrix.trace]


/-! ## Pointwise null-cone linear algebra -/

/-- Evaluation of a symmetric coordinate matrix as a real quadratic form. -/
def quadraticValue (B : Components) (x : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, B i j * x i * x j

/-- Standard Lorentz form used only for the pointwise null-cone algebra. -/
def lorentzReference : Components := minkowski

private theorem cone_form_eq (B : Components) (hSym : ∀ i j, B i j = B j i)
    (hCone : ∀ x, quadraticValue lorentzReference x = 0 → quadraticValue B x = 0) :
    B = (-B 0 0) • lorentzReference := by
  have h01p := hCone ![1, 1, 0, 0] (by
    simp (config := { decide := true })
      [quadraticValue, lorentzReference, minkowski, Fin.sum_univ_four])
  have h01n := hCone ![1, -1, 0, 0] (by
    simp (config := { decide := true })
      [quadraticValue, lorentzReference, minkowski, Fin.sum_univ_four])
  have h02p := hCone ![1, 0, 1, 0] (by
    simp (config := { decide := true })
      [quadraticValue, lorentzReference, minkowski, Fin.sum_univ_four])
  have h02n := hCone ![1, 0, -1, 0] (by
    simp (config := { decide := true })
      [quadraticValue, lorentzReference, minkowski, Fin.sum_univ_four])
  have h03p := hCone ![1, 0, 0, 1] (by
    simp (config := { decide := true })
      [quadraticValue, lorentzReference, minkowski, Fin.sum_univ_four])
  have h03n := hCone ![1, 0, 0, -1] (by
    simp (config := { decide := true })
      [quadraticValue, lorentzReference, minkowski, Fin.sum_univ_four])
  simp (config := { decide := true })
    [quadraticValue, Fin.sum_univ_four] at h01p h01n h02p h02n h03p h03n
  have h01 : B 0 1 = 0 := by linarith [hSym 0 1]
  have h02 : B 0 2 = 0 := by linarith [hSym 0 2]
  have h03 : B 0 3 = 0 := by linarith [hSym 0 3]
  have h10 : B 1 0 = 0 := by linarith [hSym 0 1]
  have h20 : B 2 0 = 0 := by linarith [hSym 0 2]
  have h30 : B 3 0 = 0 := by linarith [hSym 0 3]
  have h11 : B 1 1 = -B 0 0 := by linarith
  have h22 : B 2 2 = -B 0 0 := by linarith
  have h33 : B 3 3 = -B 0 0 := by linarith
  have h12p := hCone ![5, 3, 4, 0] (by
    simp (config := { decide := true })
      [quadraticValue, lorentzReference, minkowski, Fin.sum_univ_four]
    norm_num)
  have h13p := hCone ![5, 3, 0, 4] (by
    simp (config := { decide := true })
      [quadraticValue, lorentzReference, minkowski, Fin.sum_univ_four]
    norm_num)
  have h23p := hCone ![5, 0, 3, 4] (by
    simp (config := { decide := true })
      [quadraticValue, lorentzReference, minkowski, Fin.sum_univ_four]
    norm_num)
  simp (config := { decide := true }) [quadraticValue, Fin.sum_univ_four] at h12p h13p h23p
  have h12 : B 1 2 = 0 := by linarith [hSym 1 2]
  have h13 : B 1 3 = 0 := by linarith [hSym 1 3]
  have h23 : B 2 3 = 0 := by linarith [hSym 2 3]
  have h21 : B 2 1 = 0 := by linarith [hSym 1 2]
  have h31 : B 3 1 = 0 := by linarith [hSym 1 3]
  have h32 : B 3 2 = 0 := by linarith [hSym 2 3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [lorentzReference, minkowski, h01, h02, h03,
      h10, h20, h30, h11, h22, h33, h12, h13, h23, h21, h31, h32]

/-- A nonzero symmetric form vanishing on the Lorentz null cone is a nonzero
scalar multiple of the Lorentz form. One-way cone containment already suffices. -/
theorem null_cone_proportional (B : Components) (hSym : ∀ i j, B i j = B j i)
    (hB : B ≠ 0)
    (hCone : ∀ x, quadraticValue lorentzReference x = 0 → quadraticValue B x = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ B = c • lorentzReference := by
  have h := cone_form_eq B hSym hCone
  refine ⟨-B 0 0, ?_, h⟩
  intro hc
  apply hB
  simpa [hc] using h

/-- Positive spatial normalization selects the positive scalar. This hypothesis is
explicit; the theorem does not construct a Lorentz coframe or prove its signature. -/
theorem null_cone_positive_proportional (B : Components)
    (hSym : ∀ i j, B i j = B j i) (hSpace : 0 < B 1 1)
    (hCone : ∀ x, quadraticValue lorentzReference x = 0 → quadraticValue B x = 0) :
    ∃ c : ℝ, 0 < c ∧ B = c • lorentzReference := by
  have h := cone_form_eq B hSym hCone
  refine ⟨-B 0 0, ?_, h⟩
  have h11 : B 1 1 = -B 0 0 := by
    simpa [lorentzReference, minkowski] using congrArg (fun M : Components ↦ M 1 1) h
  rwa [← h11]

end SKEFTHawking.DoubleCopy.AcousticKerrSchild
