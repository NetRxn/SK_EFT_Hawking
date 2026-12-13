import SKEFTHawking.TorusProductLift
import SKEFTHawking.TorusProductChart

/-!
# The product reference from the ordered normal directions

Work in the two original Euclidean planes. The first and third columns of
the moving product frame give the two radial axes. The normal order is
fixed by the two components of the cut. The remaining axis is supplied
by a unit vector in the plane of the two circle tangents.
-/
namespace SKEFTHawking.SurfaceAdapted

open CircleWindingCocycle KummerHomologyT2 PinPlusTorusSphere
open SurfaceComparison SurfacePinReturn ADW.SimplicialSelection ADW.FiniteGrassmannCoframe
noncomputable section

theorem embedded_coords (k : WithTop ℕ∞) (e : Edge) (d : Parameter) :
    torusProductChart (emb (k := k) (rl (X := TwoTorus) e d)) = coords e d :=
  torusProductChart_emb (k := k) _

/-- These are the two directions read by the actual differential, in its given order. -/
theorem normal_directions (e : Edge) (d : Parameter) :
    let p := coords e d
    fderiv ℝ torusCut p (p.1,p.2) = (4,0) ∧
    fderiv ℝ torusCut p (p.1,-p.2) = (0,4) := by
  let p := coords e d
  have h : torusCut p = 0 :=
    (torusCut_eq_zero_iff_in_embedded_product.{0} (k := 0) p).mpr
      ⟨rl (X := TwoTorus) e d, embedded_coords 0 e d⟩
  obtain ⟨hu,hv⟩ := (torusCut_eq_zero_iff p).mp h
  change fderiv ℝ torusCut p (p.1,p.2) = (4,0) ∧ fderiv ℝ torusCut p (p.1,-p.2) = (0,4)
  norm_num [torusCut_fderiv_apply, inner_neg_right, real_inner_self_eq_norm_sq, hu,hv]

/-- On the unit product and for unit `(u,v)`, this is the normalized
transverse triple. The two factors of 1/√2 in the
ordered normal pair contribute the factor 1/2. There is no lift argument. -/
def productReference (p : PlanePoint × PlanePoint) (u v : ℝ) : Mat :=
  let F := productAxes p
  ((u : ℂ) • F 1 + (v : ℂ) • F 3) * ((2 : ℂ)⁻¹ • ((F 0 + F 2) * (F 0 - F 2)))

/-- Clifford image of a velocity in the recovered pair of planes. -/
def productVector (w : PlanePoint × PlanePoint) : Mat :=
  radial 0 1 w.1 + radial 2 3 w.2

/-- Use the very velocities in `normal_directions`, in differential order. -/
theorem reference_from_velocities (p : PlanePoint × PlanePoint) (u v : ℝ) :
    productReference p u v =
      ((u : ℂ) • azimuth 0 1 p.1 + (v : ℂ) • azimuth 2 3 p.2) *
        ((2 : ℂ)⁻¹ • (productVector (p.1,p.2) * productVector (p.1,-p.2))) := by
  have h : radial 2 3 (-p.2) = -radial 2 3 p.2 := by simp [radial, add_comm]
  rw [productVector, productVector]
  simp only [h, ← sub_eq_add_neg]
  rfl

private theorem column_sq {A : Mat} {F : Fin 4 → Mat} (h : Carries A F) (i : Fin 4) :
    F i * F i = 1 := by
  rw [← h.2 i]
  simp only [mul_assoc, ← mul_assoc A (sharp A), h.1, one_mul]
  rw [← mul_assoc (gamma i), axis_sq, one_mul, mul_eq_one_comm.mp h.1]

private theorem column_anti {A : Mat} {F : Fin 4 → Mat} (h : Carries A F)
    {i j : Fin 4} (hij : i ≠ j) : F i * F j = -(F j * F i) := by
  rw [← h.2 i, ← h.2 j]
  simp only [mul_assoc, ← mul_assoc A (sharp A), h.1, one_mul]
  rw [← mul_assoc (gamma i), axis_anticommutes hij, neg_mul, mul_neg, mul_assoc]

private theorem transverse_square {A : Mat} {F : Fin 4 → Mat} (h : Carries A F)
    (u v : ℝ) (hu : u ^ 2 + v ^ 2 = 1) :
    let X := (u : ℂ) • F 1 + (v : ℂ) • F 3
    let N := (2 : ℂ)⁻¹ • ((F 0 + F 2) * (F 0 - F 2))
    X * N * (X * N) = -1 := by
  have anti (i j : Fin 4) (hij : i ≠ j) := column_anti h hij
  have sq := column_sq h
  let X := (u : ℂ) • F 1 + (v : ℂ) • F 3
  let N := (2 : ℂ)⁻¹ • ((F 0 + F 2) * (F 0 - F 2))
  have hN : N = -(F 0 * F 2) := by
    unfold N
    rw [add_mul, mul_sub, mul_sub, sq, sq, anti 2 0 (by decide)]
    module
  have hX : X * X = 1 := by
    have hv : (u : ℂ)^2 + (v : ℂ)^2 = 1 := by exact_mod_cast hu
    simp only [X, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sq, anti 3 1 (by decide)]
    calc
      _ = ((u : ℂ)^2 + (v : ℂ)^2) • (1 : Mat) := by module
      _ = 1 := by rw [hv, one_smul]
  have hc (i : Fin 4) (hi : i ≠ 1) (hj : i ≠ 3) : F i * X = -(X * F i) := by
    simp only [X, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, anti i 1 hi,
      anti i 3 hj, smul_neg, neg_add]
  have hm : N * X = X * N := by
    rw [hN, neg_mul, mul_assoc, hc 2 (by decide) (by decide), mul_neg,
      ← mul_assoc, hc 0 (by decide) (by decide), neg_mul, mul_assoc, mul_neg, neg_neg]
  change X * N * (X * N) = -1
  rw [mul_assoc, ← mul_assoc N, hm, mul_assoc X, ← mul_assoc, hX, one_mul,
    hN, neg_mul_neg, mul_assoc, ← mul_assoc (F 2), anti 2 0 (by decide),
    neg_mul, mul_assoc, sq, mul_one, mul_neg, sq]

theorem productReference_sq (e : Edge) (d : Parameter) (u v : ℝ)
    (h : u ^ 2 + v ^ 2 = 1) :
    productReference (coords e d) u v * productReference (coords e d) u v = -1 :=
  transverse_square (productLift_carries e d) u v h
end
end SKEFTHawking.SurfaceAdapted
