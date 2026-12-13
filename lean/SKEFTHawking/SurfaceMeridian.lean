import SKEFTHawking.PinPlusGaussDeck
import SKEFTHawking.PinPlusSemicircle
import SKEFTHawking.RP2EquatorialInclusion

/-!
# The equatorial meridian of the characteristic surface

The meridian on the sphere cover of `ℝP²` lands on the zeroth spherical semicircle under the
equatorial inclusion into the sphere cover of `ℝP⁴`. Its endpoints are antipodal, so it projects
to a loop on `ℝP²`.
-/

namespace SKEFTHawking.SurfaceMeridian

open RP2PointSet RP2EquatorialInclusion PinPlusSymbol

noncomputable section

/-- The lift at angle `t`, in the first two coordinates of the surface sphere. -/
def curve (t : ℝ) : S2 :=
  ⟨WithLp.toLp 2 ![Real.cos t, Real.sin t, 0], by
    rw [Metric.mem_sphere, dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, Real.cos_sq_add_sin_sq]⟩

theorem continuous_curve : Continuous curve := by
  apply Continuous.subtype_mk
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    (f := fun t ↦ ![Real.cos t, Real.sin t, 0]) ?_
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

/-- The meridian starts at the first coordinate pole. -/
def u : S2 := curve 0

theorem curve_pi : curve Real.pi = -u := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [curve, u]

/-- Zero extension and the ambient split coordinates recover the zeroth semicircle. -/
theorem split_embS2_curve (t : ℝ) : Deck.splitSphere (embS2 (curve t)) = Semicircle.path 0 t := by
  apply Subtype.ext
  apply Prod.ext
  · simp [Deck.splitSphere, Semicircle.path, curve]
  · funext i
    fin_cases i <;> simp [Deck.splitSphere, Semicircle.path, curve]

/-- The meridian reparametrized from the unit interval lifts the projective loop from `u` to
its antipode. -/
def p : Path u (-u) where
  toFun t := curve ((t : ℝ) * Real.pi)
  continuous_toFun := continuous_curve.comp (continuous_subtype_val.mul_const _)
  source' := by simp [u]
  target' := by simpa using curve_pi

theorem p_apply (t : unitInterval) : p t = curve ((t : ℝ) * Real.pi) := rfl

theorem split_embS2_p (t : unitInterval) :
    Deck.splitSphere (embS2 (p t)) = Semicircle.path 0 ((t : ℝ) * Real.pi) :=
  split_embS2_curve _

/-- The projection of the lifted meridian to the surface is closed by the deck relation. -/
def projectiveLoop : Path (Quotient.mk'' u : RP2) (Quotient.mk'' u) :=
  (p.map continuous_quotient_mk').cast rfl (RP2Manifold.mk_neg u).symm

/-- The projective image under the surface inclusion is the class of the same ambient lift. -/
theorem embRP2_projectiveLoop (t : unitInterval) :
    embRP2 (projectiveLoop t) = Quotient.mk'' (embS2 (p t)) :=
  embRP2_mk (p t)

end

end SKEFTHawking.SurfaceMeridian
