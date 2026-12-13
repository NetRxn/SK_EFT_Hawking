import SKEFTHawking.TorusWindingCoordinates
import SKEFTHawking.SurfaceFrameTransport
import SKEFTHawking.SurfacePlaneRotor

/-!
# Spin return of the moving product frame

We use the radial and tangent columns in each original plane, in that order.
The adapted normals are the sum and difference of the radial columns.
This is transport of the product frame, not along an arbitrary tangent framing.
-/
namespace SKEFTHawking.SurfaceAdapted

open CircleWindingCocycle KummerHomologyT2 KummerT4GramCross
open SurfaceComparison ADW.FiniteGrassmannCoframe ADW.SimplicialSelection
open Matrix
noncomputable section

abbrev PlanePoint := EuclideanSpace ℝ (Fin 2)

def radial (i j : Fin 4) (z : PlanePoint) : Mat :=
  (z 0 : ℂ) • gamma i + (z 1 : ℂ) • gamma j

def azimuth (i j : Fin 4) (z : PlanePoint) : Mat :=
  -(z 1 : ℂ) • gamma i + (z 0 : ℂ) • gamma j

def productAxes (p : PlanePoint × PlanePoint) : Fin 4 → Mat :=
  ![radial 0 1 p.1, azimuth 0 1 p.1, radial 2 3 p.2, azimuth 2 3 p.2]

def coords (e : Edge) (d : Parameter) : PlanePoint × PlanePoint :=
  ((rl (X := TwoTorus) e d).1.val, (rl (X := TwoTorus) e d).2.val)

/-- The explicit lift uses the two continuous, independently anchored angle paths. -/
def productLift (e : Edge) (d : Parameter) : Mat :=
  rotor 0 1 (angleLift (firstCircle e) d) * rotor 2 3 (angleLift (secondCircle e) d)

theorem continuous_productLift (e : Edge) : Continuous (productLift e) :=
  ((continuous_rotor 0 1).comp (angleLift (firstCircle e)).continuous).mul
    ((continuous_rotor 2 3).comp (angleLift (secondCircle e)).continuous)

/-- The action on all four axes is determined from the points alone. -/
theorem productLift_carries (e : Edge) (d : Parameter) :
    Carries (productLift e d) (productAxes (coords e d)) := by
  let t := angleLift (firstCircle e) d
  let s := angleLift (secondCircle e) d
  have h : (0 : Fin 4) ≠ 1 := by decide
  have k : (2 : Fin 4) ≠ 3 := by decide
  obtain ⟨h0,h1⟩ := plane_coordinates (rl (X := TwoTorus) e d).1 t (lifted_exp _ d)
  obtain ⟨h2,h3⟩ := plane_coordinates (rl (X := TwoTorus) e d).2 s (lifted_exp _ d)
  constructor
  · unfold productLift
    rw [sharp_mul, mul_assoc, ← mul_assoc (rotor 2 3 _), rotor_mul_sharp k, one_mul,
      rotor_mul_sharp h]
  intro i
  unfold productLift
  rw [sharp_mul, mul_assoc, mul_assoc, ← mul_assoc (sharp (rotor 0 1 _)),
    ← mul_assoc (sharp (rotor 0 1 _) * gamma i)]
  rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with rfl|rfl|rfl|rfl
  · rw [rotor_conj_first h, ← mul_assoc]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      rotor_conj_other (k := 0) k (by decide) (by decide),
      rotor_conj_other (k := 1) k (by decide) (by decide)]
    change _ = radial 0 1 (rl (X := TwoTorus) e d).1.val
    rw [radial, h0, h1]
  · rw [rotor_conj_second h, ← mul_assoc]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      rotor_conj_other (k := 0) k (by decide) (by decide),
      rotor_conj_other (k := 1) k (by decide) (by decide)]
    change _ = azimuth 0 1 (rl (X := TwoTorus) e d).1.val
    rw [azimuth, h0, h1]
  · rw [rotor_conj_other h (by decide) (by decide), ← mul_assoc, rotor_conj_first k]
    change _ = radial 2 3 (rl (X := TwoTorus) e d).2.val
    rw [radial, h2, h3]
  · rw [rotor_conj_other h (by decide) (by decide), ← mul_assoc, rotor_conj_second k]
    change _ = azimuth 2 3 (rl (X := TwoTorus) e d).2.val
    rw [azimuth, h2, h3]

theorem productLift_end (e : Edge) (he : rl (X := TwoTorus) e v1 = rl e v0) :
    productLift e v1 = ((-1 : ℂ) ^ (a2f e + a2s e)) • productLift e v0 := by
  have h : firstCircle e v1 = firstCircle e v0 := by
    simp only [firstCircle, ContinuousMap.comp_apply, he]
  have k : secondCircle e v1 = secondCircle e v0 := by
    simp only [secondCircle, ContinuousMap.comp_apply, he]
  unfold productLift rotor
  rw [half_turn_wind _ _ h, half_turn_wind _ _ k, first_wind, second_wind,
    smul_mul_assoc, mul_smul_comm, smul_smul, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]

/-- Every continuous normalized realization has the same return sign.
No starting lift, winding bounds or choice of sign at either endpoint is supplied. -/
theorem product_return (e : Edge) (he : rl (X := TwoTorus) e v1 = rl e v0)
    (A : Parameter → Mat) (ca : Continuous A)
    (ha : ∀ d, Carries (A d) (productAxes (coords e d))) :
    A v1 = ((-1 : ℂ) ^ (a2f e + a2s e)) • A v0 := by
  have hp := productLift_carries e
  rcases (ha v0).sign (hp v0) with h|h
  · rw [carries_unique ca (continuous_productLift e) ha hp h]
    exact productLift_end e he
  · have hn (d) : Carries (-productLift e d) (productAxes (coords e d)) := by
      obtain ⟨hn,hg⟩ := hp d
      have neg (X : Mat) : sharp (-X) = -sharp X := by simp [sharp]
      constructor
      · rw [neg, neg_mul_neg, hn]
      · intro i
        rw [neg, neg_mul, neg_mul_neg, hg]
    rw [carries_unique ca (continuous_productLift e).neg ha hn h]
    simp only [Pi.neg_apply, productLift_end e he, smul_neg]

end
end SKEFTHawking.SurfaceAdapted
