import SKEFTHawking.TorusFrameSelection

/-!
# Tangent rotation in the product trivialization

A continuous circle-valued direction rotates the two tangent columns while
keeping both radial axes fixed. The closing criterion for the product
enhancement is exactly a parity condition on this extra winding.
The direction is input. Its identification with the normalized velocity
of a regular curve and the parity law for simple curves are separate questions.
-/

namespace SKEFTHawking.SurfaceAdapted
open CircleWindingCocycle KummerHomologyT2 KummerT4GramCross SurfaceComparison
open ADW.SimplicialSelection ADW.FiniteGrassmannCoframe Matrix
noncomputable section

/-- Change the tangent basis in the product coordinates, preserving the ordered normals. -/
def tangentAxes (F : Fin 4 → Mat) (z : Circle) : Fin 4 → Mat :=
  ![F 0, ((z : ℂ).re : ℂ) • F 1 + ((z : ℂ).im : ℂ) • F 3, F 2,
    -((z : ℂ).im : ℂ) • F 1 + ((z : ℂ).re : ℂ) • F 3]

theorem Carries.rotate {A : Mat} {F : Fin 4 → Mat} (h : Carries A F) (t : ℝ) :
    Carries (rotor 1 3 t * A) (tangentAxes F (Circle.exp t)) := by
  have k : (1 : Fin 4) ≠ 3 := by decide
  constructor
  · rw [sharp_mul, mul_assoc, ← mul_assoc A, h.1, one_mul, rotor_mul_sharp k]
  intro i
  rw [sharp_mul, mul_assoc, mul_assoc, ← mul_assoc (sharp (rotor 1 3 _)),
    ← mul_assoc (sharp (rotor 1 3 _) * gamma i), ← mul_assoc]
  rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with rfl|rfl|rfl|rfl
  · rw [rotor_conj_other k (by decide) (by decide), h.2]
    rfl
  · rw [rotor_conj_first k]
    simp [tangentAxes, mul_add, add_mul, h.2]
  · rw [rotor_conj_other k (by decide) (by decide), h.2]
    rfl
  · rw [rotor_conj_second k]
    simp [tangentAxes, mul_add, add_mul, h.2]

def tangentLift (e : Edge) (f : C(Parameter, Circle)) (d : Parameter) : Mat :=
  rotor 1 3 (angleLift f d) * productLift e d

theorem tangentLift_continuous (e : Edge) (f : C(Parameter, Circle)) :
    Continuous (tangentLift e f) :=
  ((continuous_rotor 1 3).comp (angleLift f).continuous).mul (continuous_productLift e)

theorem tangentLift_carries (e : Edge) (f : C(Parameter, Circle)) (d : Parameter) :
    Carries (tangentLift e f d) (tangentAxes (productAxes (coords e d)) (f d)) := by
  simpa only [tangentLift, lifted_exp] using (productLift_carries e d).rotate (angleLift f d)

theorem tangent_return (e : Edge) (he : rl (X := TwoTorus) e v1 = rl e v0)
    (f : C(Parameter, Circle)) (hf : f v1 = f v0) (A : Parameter → Mat) (ca : Continuous A)
    (ha : ∀ d, Carries (A d) (tangentAxes (productAxes (coords e d)) (f d))) :
    A v1 = ((-1 : ℂ) ^ (windMap f + (a2f e + a2s e))) • A v0 := by
  have ht : tangentLift e f v1 =
      ((-1 : ℂ) ^ (windMap f + (a2f e + a2s e))) • tangentLift e f v0 := by
    unfold tangentLift rotor
    rw [half_turn_wind _ _ hf, productLift_end e he, smul_mul_assoc, mul_smul_comm,
      smul_smul, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  exact carries_return ca (tangentLift_continuous e f) ha (tangentLift_carries e f) ht

/-- The product enhancement passes precisely for odd tangent winding on
the zero class and even tangent winding on the other three classes. -/
theorem tangent_criterion (e : Edge) (he : rl (X := TwoTorus) e v1 = rl e v0)
    (f : C(Parameter, Circle)) (hf : f v1 = f v0) (A : Parameter → Mat) (ca : Continuous A)
    (ha : ∀ d, Carries (A d) (tangentAxes (productAxes (coords e d)) (f d)))
    (u v : ℝ) (hu : u ^ 2 + v ^ 2 = 1) (U V : Matˣ) :
    Closes U V (A v1 * sharp (A v0)) (productReference (coords e v0) u v)
      (productForm.q (windVector e)) ↔ (Odd (windMap f) ↔ windVector e = 0) := by
  have hj := productReference_sq e v0 u v hu
  have htable : ∀ x y z : ZMod 2,
      (productForm.q ![x,y] = if z + (x + y) = 0 then 2 else 0) ↔
        (z ≠ 0 ↔ (![x,y] : Fin 2 → ZMod 2) = 0) := by decide
  rw [tangent_return e he f hf A ca ha, smul_mul_assoc, (ha v0).1, neg_one_zpow_eq_ite,
    ← Int.not_even_iff_odd, windVector]
  simp only [← ZMod.intCast_eq_zero_iff_even, Int.cast_add]
  rw [← htable _ _ (windMap f)]
  split
  · rw [one_smul]
    exact (closes_scalar U V _ hj _).2
  · rw [neg_smul, one_smul]
    exact (closes_scalar U V _ hj _).1

/-- Use the perpendicular to the first tangent column, so no transverse
axis or lift sign is chosen by looking at the return. -/
theorem directed_criterion (e : Edge) (he : rl (X := TwoTorus) e v1 = rl e v0)
    (f : C(Parameter, Circle)) (hf : f v1 = f v0) (A : Parameter → Mat) (ca : Continuous A)
    (ha : ∀ d, Carries (A d) (tangentAxes (productAxes (coords e d)) (f d)))
    (U V : Matˣ) :
    Closes U V (A v1 * sharp (A v0))
      (productReference (coords e v0) (-(f v0 : ℂ).im) (f v0 : ℂ).re)
      (productForm.q (windVector e)) ↔ (Odd (windMap f) ↔ windVector e = 0) := by
  apply tangent_criterion e he f hf A ca ha
  rw [neg_sq, add_comm, sq, sq]
  exact (Complex.normSq_apply (f v0 : ℂ)).symm.trans (Circle.normSq_coe _)

end
end SKEFTHawking.SurfaceAdapted
