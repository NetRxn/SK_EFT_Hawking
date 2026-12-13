import SKEFTHawking.SurfaceLiftClassification
import SKEFTHawking.SurfaceTransverseVolume

/-!
# Oriented transverse frames for the equatorial comparison

Fix the directed meridian. Orthogonally recombine the transverse three-frame, allowing
mixing between the transverse tangent line and the ordered normal plane.
The Clifford product changes by the orientation determinant. The closing
test uses the inverse coordinate direction to the lift, allowing independent
source and target bases.

The result concerns this cover, the chosen meridian direction and the standard
projective polar form. It does not derive a preferred ambient orientation,
a general quadratic enhancement or bordism invariance.
-/

namespace SKEFTHawking.SurfaceNormalOrientation
open SurfacePinReturn SurfaceComparison SurfaceDoubleLift ADW.FiniteGrassmannCoframe Matrix
open RP2PointSet PinPlusSymbol Brown Brown.Z4Quadratic
noncomputable section

/-- The transverse tangent Clifford vector of a source representative. -/
def acrossAxis (x : S2) : Mat := tangent ![-x.val 2 / rho x, x.val 1 / rho x]

/-- The transverse axis is unit away from the poles. -/
theorem acrossAxis_sq (x : S2) (hx : rho x ≠ 0) :
    acrossAxis x * acrossAxis x = 1 := by
  let r := across x hx
  have h : (r.a : ℂ)^2 + (r.b : ℂ)^2 = 1 := by exact_mod_cast r.unit
  have e : gamma 0 * gamma 1 = -(gamma 1 * gamma 0) := axisZero_anticommutes 0
  let A := (r.a : ℂ) • gamma 0 + (r.b : ℂ) • gamma 1
  change A * A = 1
  simp only [A, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, axis_sq, e]
  calc
    _ = ((r.a : ℂ)^2 + (r.b : ℂ)^2) • (1 : Mat) := by module
    _ = _ := by rw [h, one_smul]

/-- The transverse tangent axis anticommutes with both normal generators. -/
theorem acrossAxis_anti (x : S2) (i : Fin 4) (hi : i = 2 ∨ i = 3) :
    acrossAxis x * gamma i = -(gamma i * acrossAxis x) := by
  have e : (0 : Fin 4) ≠ i := by rcases hi with rfl | rfl <;> decide
  have f : (1 : Fin 4) ≠ i := by rcases hi with rfl | rfl <;> decide
  rw [acrossAxis, tangent, add_mul, smul_mul_assoc, smul_mul_assoc, axis_anticommutes e,
    axis_anticommutes f, mul_add, mul_smul_comm, mul_smul_comm, smul_neg, smul_neg, neg_add]

/-- Use the given order of the two normal axes. -/
theorem acrossAxis_reference (x : S2) :
    acrossAxis x * (gamma 2 * gamma 3) = overlapReference x := by
  rw [overlapReference, ambient]
  rfl

/-- A change of source and target coordinates acts in opposite directions
on the transition and the closing map. The test uses their composite. -/
theorem closing_invariant (U V : Matˣ) (A B : Mat) :
    (↑V * A * ↑U⁻¹) * (↑U * B * ↑V⁻¹) = -1 ↔ A * B = -1 := by
  have h : (↑V * A * ↑U⁻¹) * (↑U * B * ↑V⁻¹) = ↑V * (A * B) * ↑V⁻¹ := by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [h]
  constructor
  · intro e
    have g := congrArg (fun X : Mat ↦ ↑V⁻¹ * X * V) e
    simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one,
      neg_mul, mul_neg, one_mul] using g
  · intro e
    rw [e, mul_neg, mul_one, neg_mul, Units.mul_inv]

/-- Reversing the triple while holding the signed transition fixed
reverses the refinement for every opposite-sheet overlap. -/
theorem reversed_overlap_selects (l : Deck.Sign) {i j : S2} {p : RP2}
    (hp : p ∈ region i ∩ region j) (hop : sheet j p = -sheet i p)
    (Q : Z4Quadratic (Fin 1)) (hQ : Q.B = (stdQuadratic 1).B) :
    lifts l i j p * turn (-overlapReference (sheet i p)) ((Q.q testVector).val * Real.pi) = -1 ↔
      Q = neg (candidate l) := by
  have hr := rho_ne (sheet i p) (sheet_info hp.1).2.2 (hop ▸ (sheet_info hp.2).2.2)
  let J := overlapReference (sheet i p)
  have hJ : J * J = -1 := square _ _ (across (sheet i p) hr).unit
  have hn : turn (-J) ((Q.q testVector).val * Real.pi) =
      -turn J ((Q.q testVector).val * Real.pi) := by
    rw [turn_mul_pi _ (by rw [neg_mul_neg, hJ]), turn_mul_pi J hJ, testVector_one]
    rcases alternatives Q hQ with rfl | rfl
    · rw [show ((stdQuadratic 1).q 1).val = 1 by decide, pow_one, pow_one]
    · rw [show ((neg (stdQuadratic 1)).q 1).val = 3 by decide, pow_succ, neg_sq, mul_neg, ← pow_succ]
  let l' : Deck.Sign := match l with | .negative => .positive | .positive => .negative
  have hA : -lifts l i j p = lifts l' i j p := by
    rw [lifts, lifts, hop, changeLift, changeLift, if_neg (Ne.symm (ne_neg_of_mem_unit_sphere ℝ _)),
      if_neg (Ne.symm (ne_neg_of_mem_unit_sphere ℝ _))]
    cases l <;> simp [l', flip, PinPlusSpectralResponse.Lift.firstSign]
  have hc : neg (candidate l) = candidate l' := by
    cases l
    · apply Z4Quadratic.ext
      exact funext (by decide)
    · rfl
  change lifts l i j p * turn (-J) _ = _ ↔ _
  rw [hn, mul_neg, ← neg_mul, hA, hc]
  exact overlap_selects l' hp hop Q hQ

/-- Orthogonally recombine the transverse triple. The first vector is the
in-surface perpendicular, and the other two are the ordered normals. -/
def transverseReference (x : S2) (R : Matrix (Fin 3) (Fin 3) ℝ) : Mat :=
  let row := transverseRow (acrossAxis x) (gamma 2) (gamma 3)
  row (R 0) * (row (R 1) * row (R 2))

/-- Only the orientation of the transverse frame enters the product. -/
theorem transverseReference_eq (x : S2) (hx : rho x ≠ 0)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R * Rᵀ = 1) :
    transverseReference x R = (R.det : ℂ) • overlapReference x := by
  rw [← acrossAxis_reference]
  exact transverse_volume _ _ _ (acrossAxis_sq x hx) (axis_sq 2) (axis_sq 3)
    (acrossAxis_anti x 2 (.inl rfl)) (acrossAxis_anti x 3 (.inr rfl))
    (axis_anticommutes (by decide)) R hR

/-- For a fixed directed passage, the ordered test depends on the transverse
orientation alone. The two endpoint coordinate systems can change independently
provided the closing map is re-expressed in the reverse direction. -/
theorem transverse_overlap_selects (l : Deck.Sign) {i j : S2} {p : RP2}
    (hp : p ∈ region i ∩ region j) (hop : sheet j p = -sheet i p)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R * Rᵀ = 1) (U V : Matˣ)
    (Q : Z4Quadratic (Fin 1)) (hQ : Q.B = (stdQuadratic 1).B) :
    (↑V * lifts l i j p * ↑U⁻¹) *
      (↑U * turn (transverseReference (sheet i p) R) ((Q.q testVector).val * Real.pi) * ↑V⁻¹) = -1 ↔
      Q = if R.det = 1 then candidate l else neg (candidate l) := by
  have hr := rho_ne (sheet i p) (sheet_info hp.1).2.2 (hop ▸ (sheet_info hp.2).2.2)
  have hd : R.det = 1 ∨ R.det = -1 := by
    have h := congrArg Matrix.det hR
    rw [det_mul, det_transpose, det_one] at h
    apply eq_or_eq_neg_of_sq_eq_sq
    rw [sq, h, one_pow]
  rw [closing_invariant, transverseReference_eq _ hr _ hR]
  rcases hd with h|h
  · rw [if_pos h, h, Complex.ofReal_one, one_smul]
    exact overlap_selects l hp hop Q hQ
  · rw [if_neg (show R.det ≠ 1 by rw [h]; norm_num), h, Complex.ofReal_neg,
      Complex.ofReal_one, neg_smul, one_smul]
    exact reversed_overlap_selects l hp hop Q hQ

/-- Every normalized family with identical coordinates on identical sheets gives
a single deck sign across the whole atlas. With that sign fixed, the oriented
test works at every opposite-sheet overlap, with independent endpoint bases. -/
theorem coherent_transverse_selection {A : S2 → S2 → RP2 → Mat}
    (ha : Family region charts A) (hc : Composes region A) (hs : SameSheet A) :
    ∃! l, MatchesLift A l ∧
      ∀ i j p, p ∈ region i ∩ region j → sheet j p = -sheet i p →
      ∀ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 →
      ∀ (U V : Matˣ) (Q : Z4Quadratic (Fin 1)), Q.B = (stdQuadratic 1).B →
      ((↑V * A i j p * ↑U⁻¹) *
        (↑U * turn (transverseReference (sheet i p) R) ((Q.q testVector).val * Real.pi) * ↑V⁻¹) =
          -1 ↔ Q = if R.det = 1 then candidate l else neg (candidate l)) := by
  obtain ⟨l, hl, hu⟩ := classify_same_sheet_lifts ha hc hs
  refine ⟨l, ⟨hl, ?_⟩, fun k hk ↦ hu k hk.1⟩
  intro i j p hp hop R hR U V Q hQ
  rw [hl i j p hp.1 hp.2]
  exact transverse_overlap_selects l hp hop R hR U V Q hQ

end
end SKEFTHawking.SurfaceNormalOrientation
