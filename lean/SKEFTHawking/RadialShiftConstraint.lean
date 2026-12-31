import SKEFTHawking.StationaryRadialMass
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cartesian constraints for a stationary radial shift

On a flat spatial slice with stationary metric and unit lapse we use the sign
convention K = sym ∂β, with β(x) = −v(r)x/r. All statements involving the
radius derivative exclude the origin. No spherical divergence formula is assumed.
-/

noncomputable section
namespace SKEFTHawking.RadialShiftConstraint

open ADMFormalism StationaryRadialMass

/-- Euclidean radius in the Cartesian slice. -/
def radius (x : Vec3) : ℝ := √(sumFin3 fun i ↦ x i ^ 2)

/-- Cartesian line through x in direction i. -/
def line (x : Vec3) (i : Fin 3) (t : ℝ) : Vec3 := fun j ↦ x j + t * flat i j

variable {x : Vec3} {v : ℝ → ℝ} {r : ℝ}

@[simp] private lemma line_zero (x : Vec3) (i : Fin 3) : line x i 0 = x := by
  ext j
  simp [line]

private lemma coordinate (x : Vec3) (i j : Fin 3) :
    HasDerivAt (fun t ↦ line x i t j) (flat i j) 0 := by
  simpa [line] using ((hasDerivAt_id' (0 : ℝ)).mul_const (flat i j)).const_add (x j)

private lemma radius_sq (x : Vec3) : radius x ^ 2 = sumFin3 fun i ↦ x i ^ 2 :=
  Real.sq_sqrt (by unfold sumFin3; positivity)

/-- Radial chain rule in any of the three Cartesian directions. -/
theorem radius_partial (hx : 0 < radius x) (i : Fin 3) :
    HasDerivAt (fun t ↦ radius (line x i t)) (x i / radius x) 0 := by
  have h : HasDerivAt (fun t ↦ sumFin3 fun j ↦ line x i t j ^ 2) (2 * x i) 0 := by
    convert (((coordinate x i 0).pow 2).add ((coordinate x i 1).pow 2)).add
      ((coordinate x i 2).pow 2) using 1
    · rfl
    fin_cases i <;> norm_num [flat]
  have hn : (sumFin3 fun j ↦ line x i 0 j ^ 2) ≠ 0 := by
    rw [line_zero, ← radius_sq]
    positivity
  convert h.sqrt hn using 1
  · rfl
  rw [line_zero]
  change _ = 2 * x i / (2 * radius x)
  field_simp

/-- Tangential factor in the shift. -/
def b (v : ℝ → ℝ) (r : ℝ) : ℝ := -v r / r

/-- Coefficient of the rank-one term in its gradient. -/
def c (v : ℝ → ℝ) (r : ℝ) : ℝ := deriv (b v) r / r

/-- Radial Cartesian shift. -/
def shift (v : ℝ → ℝ) (x : Vec3) : Vec3 := fun i ↦ b v (radius x) * x i

/-- Cartesian derivative along a coordinate line. -/
def d (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) : ℝ := deriv (fun t ↦ f (line x i t)) 0

/-- Extrinsic curvature from the symmetrized shift gradient. -/
def K (v : ℝ → ℝ) (x : Vec3) : ExtrinsicCurvature := fun i j ↦
  (d (fun y ↦ shift v y j) x i + d (fun y ↦ shift v y i) x j) / 2

private lemma db (hr : 0 < r) (hv : DifferentiableAt ℝ v r) :
    HasDerivAt (b v) ((-deriv v r * r - -v r * 1) / r ^ 2) r :=
  hv.hasDerivAt.neg.div (hasDerivAt_id' r) hr.ne'

private lemma along {f : ℝ → ℝ} (hx : 0 < radius x)
    (hf : DifferentiableAt ℝ f (radius x)) (i : Fin 3) :
    HasDerivAt (fun t ↦ f (radius (line x i t)))
      (deriv f (radius x) * (x i / radius x)) 0 := by
  exact hf.hasDerivAt.comp_of_eq 0 (radius_partial hx i) (congrArg radius (line_zero x i).symm)

/-- The unsymmetrized gradient is already symmetric. -/
theorem shift_partial (hx : 0 < radius x) (hv : DifferentiableAt ℝ v (radius x))
    (i j : Fin 3) :
    d (fun y ↦ shift v y j) x i =
      b v (radius x) * flat i j + c v (radius x) * x i * x j := by
  unfold d shift
  erw [((along hx (db hx hv).differentiableAt i).mul (coordinate x i j)).deriv]
  rw [line_zero]
  unfold c
  ring

/-- Isotropic plus rank-one representation in Cartesian coordinates. -/
theorem K_eq (hx : 0 < radius x) (hv : DifferentiableAt ℝ v (radius x))
    (i j : Fin 3) :
    K v x i j = b v (radius x) * flat i j + c v (radius x) * x i * x j := by
  rw [K, shift_partial hx hv, shift_partial hx hv, show flat j i = flat i j by
    simp [flat, eq_comm]]
  ring

private lemma radial_factor (hr : 0 < r) (hv : DifferentiableAt ℝ v r) :
    b v r + c v r * r ^ 2 = -deriv v r := by
  rw [c, (db hr hv).deriv, b]
  field_simp
  ring

private lemma action (hx : 0 < radius x) (hv : DifferentiableAt ℝ v (radius x))
    (u : Vec3) (i : Fin 3) :
    sumFin3 (fun j ↦ K v x i j * u j) =
      b v (radius x) * u i + c v (radius x) * x i * sumFin3 (fun j ↦ x j * u j) := by
  fin_cases i <;> norm_num [sumFin3, K_eq hx hv, flat] <;> ring

/-- The position vector is a radial eigenvector. -/
theorem radial (hx : 0 < radius x) (hv : DifferentiableAt ℝ v (radius x)) (i : Fin 3) :
    sumFin3 (fun j ↦ K v x i j * x j) = -deriv v (radius x) * x i := by
  rw [action hx hv, ← radial_factor hx hv, radius_sq]
  unfold sumFin3
  ring

/-- On the whole tangent plane K acts by the same scalar. -/
theorem tangent (hx : 0 < radius x) (hv : DifferentiableAt ℝ v (radius x))
    (u : Vec3) (hu : sumFin3 (fun j ↦ x j * u j) = 0) (i : Fin 3) :
    sumFin3 (fun j ↦ K v x i j * u j) = -v (radius x) / radius x * u i := by
  rw [action hx hv, hu, mul_zero, add_zero, b]

private lemma trace_form (hx : 0 < radius x) (hv : DifferentiableAt ℝ v (radius x)) :
    extrinsicCurvatureTrace (K v x) flat =
      3 * b v (radius x) + c v (radius x) * radius x ^ 2 := by
  rw [radius_sq]
  norm_num [extrinsicCurvatureTrace, sumFin3, K_eq hx hv, flat]
  ring

/-- Cartesian trace agrees with the orthonormal radial reduction. -/
theorem trace (hx : 0 < radius x) (hv : DifferentiableAt ℝ v (radius x)) :
    extrinsicCurvatureTrace (K v x) flat =
      extrinsicCurvatureTrace (curvature v (radius x)) flat := by
  rw [trace_form hx hv, trace_eq, ← radial_factor hx hv]
  unfold b
  ring

private lemma square_form (x : Vec3) (a e : ℝ) :
    extrinsicCurvatureSquared (fun i j ↦ a * flat i j + e * x i * x j) flat =
      (a + e * radius x ^ 2) ^ 2 + 2 * a ^ 2 := by
  rw [radius_sq]
  norm_num [extrinsicCurvatureSquared, sumFin3, flat]
  ring

/-- Cartesian double contraction agrees with the radial reduction. -/
theorem squared (hx : 0 < radius x) (hv : DifferentiableAt ℝ v (radius x)) :
    extrinsicCurvatureSquared (K v x) flat =
      extrinsicCurvatureSquared (curvature v (radius x)) flat := by
  rw [show K v x = _ from funext fun i ↦ funext (K_eq hx hv i), square_form,
    radial_factor hx hv, squared_eq, b]
  ring

/-- Hamiltonian residual computed from the Cartesian shift. -/
def hamiltonian (v : ℝ → ℝ) (x : Vec3) (ρ : ℝ) : ℝ :=
  hamiltonianConstraint 0 (extrinsicCurvatureTrace (K v x) flat)
    (extrinsicCurvatureSquared (K v x) flat) ρ

/-- Exact transfer before imposing the constraint. -/
theorem residual_eq (hx : 0 < radius x) (hv : DifferentiableAt ℝ v (radius x)) (ρ : ℝ) :
    hamiltonian v x ρ = StationaryRadialMass.residual v (radius x) ρ := by
  rw [hamiltonian, trace hx hv, squared hx hv, StationaryRadialMass.residual]

/-- The Cartesian Hamiltonian constraint is exactly the quasi-local mass law. -/
theorem mass_law (hx : 0 < radius x) (hv : DifferentiableAt ℝ v (radius x)) (ρ : ℝ) :
    hamiltonian v x ρ = 0 ↔
      deriv (mass v) (radius x) = 4 * Real.pi * radius x ^ 2 * ρ := by
  rw [residual_eq hx hv, constraint_iff hx hv]

/-- The tensor whose divergence enters the momentum constraint. -/
def momentum (v : ℝ → ℝ) (x : Vec3) (i j : Fin 3) : ℝ :=
  K v x i j - extrinsicCurvatureTrace (K v x) flat * flat i j

private def isotropic (v : ℝ → ℝ) (r : ℝ) : ℝ := 2 * b v r + c v r * r ^ 2

private lemma momentum_eq (hx : 0 < radius x) (hv : DifferentiableAt ℝ v (radius x))
    (i j : Fin 3) :
    momentum v x i j =
      c v (radius x) * x i * x j - isotropic v (radius x) * flat i j := by
  rw [momentum, trace_form hx hv, K_eq hx hv, isotropic]
  ring

private lemma diso (hr : 0 < r) (hv : DifferentiableAt ℝ v r)
    (hc : DifferentiableAt ℝ (c v) r) :
    HasDerivAt (isotropic v) (4 * c v r * r + deriv (c v) r * r ^ 2) r := by
  have hb := (db hr hv).differentiableAt.hasDerivAt
  convert (hb.const_mul 2).add (hc.hasDerivAt.mul ((hasDerivAt_id' r).pow 2)) using 1
  · rfl
  simp only [Pi.pow_apply, c]
  field_simp
  ring

/-- Differentiate the actual tensor along coordinate i with the same first index i.
The profile is differentiable on the positive ray so the formula for K holds nearby. -/
theorem momentum_partial (hx : 0 < radius x) (hv : ∀ s > 0, DifferentiableAt ℝ v s)
    (hc : DifferentiableAt ℝ (c v) (radius x)) (i j : Fin 3) :
    d (fun y ↦ momentum v y i j) x i =
      deriv (c v) (radius x) * (x i / radius x) * x i * x j +
      c v (radius x) * (x j + x i * flat i j) -
      ((4 * c v (radius x) * radius x + deriv (c v) (radius x) * radius x ^ 2) *
        (x i / radius x)) * flat i j := by
  have hi := diso hx (hv _ hx) hc
  have h := (((along hx hc i).mul (coordinate x i i)).mul (coordinate x i j)).sub
    ((along hx hi.differentiableAt i).mul_const (flat i j))
  have he : (fun t ↦ momentum v (line x i t) i j) =ᶠ[nhds (0 : ℝ)]
      (fun t ↦ c v (radius (line x i t)) * line x i t i * line x i t j -
        isotropic v (radius (line x i t)) * flat i j) := by
    filter_upwards [(radius_partial hx i).continuousAt.eventually
      (lt_mem_nhds (show 0 < radius (line x i 0) by simpa using hx))] with t ht
    exact momentum_eq ht (hv _ ht) i j
  unfold d
  erw [he.deriv_eq, h.deriv]
  simp only [Pi.mul_apply, line_zero, hi.deriv, show flat i i = 1 by simp [flat]]
  ring

/-- Full Cartesian divergence of K − tr(K) I. -/
def divergence (v : ℝ → ℝ) (x : Vec3) (j : Fin 3) : ℝ :=
  sumFin3 fun i ↦ d (fun y ↦ momentum v y i j) x i

private lemma cancel (x : Vec3) (r a e : ℝ) (hr : 0 < r)
    (hs : r ^ 2 = sumFin3 fun i ↦ x i ^ 2) (j : Fin 3) :
    sumFin3 (fun i ↦ e * (x i / r) * x i * x j + a * (x j + x i * flat i j) -
      ((4 * a * r + e * r ^ 2) * (x i / r)) * flat i j) = 0 := by
  fin_cases j <;> norm_num [sumFin3, flat] at * <;> rw [hs] <;> field_simp <;> ring

/-- The Cartesian momentum divergence vanishes componentwise on the punctured slice. -/
theorem divergence_zero (hx : 0 < radius x) (hv : ∀ s > 0, DifferentiableAt ℝ v s)
    (hc : DifferentiableAt ℝ (c v) (radius x)) (j : Fin 3) :
    divergence v x j = 0 := by
  unfold divergence
  simp_rw [momentum_partial hx hv hc]
  exact cancel x _ _ _ hx (radius_sq x) j

private lemma dc (hr : 0 < r) (hv : ∀ s > 0, DifferentiableAt ℝ v s)
    (hv₂ : DifferentiableAt ℝ (deriv v) r) :
    DifferentiableAt ℝ (c v) r := by
  have he : c v =ᶠ[nhds r] fun s ↦ ((-deriv v s * s - -v s * 1) / s ^ 2) / s := by
    filter_upwards [lt_mem_nhds hr] with s hs
    rw [c, (db hs (hv _ hs)).deriv]
  have h := (((hv₂.neg.mul differentiableAt_id).sub ((hv _ hr).neg.mul_const 1)).div
    (differentiableAt_id.pow 2) (pow_ne_zero 2 hr.ne')).div differentiableAt_id hr.ne'
  exact h.congr_of_eventuallyEq he

/-- Both flat-slice constraints expressed solely in terms of the velocity and sources.
Only the momentum calculation needs a second derivative. No condition on the sign
of v, the evolution equations, or spatial infinity enters this local equivalence. -/
theorem constraints_iff (hx : 0 < radius x) (hv : ∀ s > 0, DifferentiableAt ℝ v s)
    (hv₂ : DifferentiableAt ℝ (deriv v) (radius x)) (ρ : ℝ) (J : Vec3) :
    (hamiltonian v x ρ = 0 ∧ ∀ j, momentumConstraint_i (divergence v x j) (J j) = 0) ↔
      deriv (mass v) (radius x) = 4 * Real.pi * radius x ^ 2 * ρ ∧ J = 0 := by
  rw [mass_law hx (hv _ hx)]
  simp [momentumConstraint_i, divergence_zero hx hv (dc hx hv hv₂), Real.pi_ne_zero,
    funext_iff]

end SKEFTHawking.RadialShiftConstraint
