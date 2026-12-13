import SKEFTHawking.TorusNormalReference
import SKEFTHawking.TorusProductForm
import SKEFTHawking.SurfaceGaugeClassification

/-!
# Oriented closing for the product and projective models

Compose a forward return with the oppositely transported reference turn.
For the product frame this reads the two winding parities. On a loop with
nonzero mod-two coordinate vector, the unique result is the product
quadratic form on that vector. For a zero vector the product frame alone
returns +1 and would give two, contradicting quadraticity at zero. This
is a limitation of the test, not an enhancement on arbitrary framed loops.
-/
namespace SKEFTHawking.SurfaceAdapted
open SurfaceComparison SurfaceNormalOrientation SurfacePinReturn Matrix
open CircleWindingCocycle KummerHomologyT2 KummerT4GramCross
open ADW.SimplicialSelection Brown Brown.Z4Quadratic PinPlusSymbol RP2PointSet
noncomputable section

/-- The two endpoint coordinate changes act in opposite directions. -/
def Closes (U V : Matˣ) (A J : Mat) (q : ZMod 4) : Prop :=
  (↑V * A * ↑U⁻¹) * (↑U * turn J (q.val * Real.pi) * ↑V⁻¹) = -1

theorem closes_iff (U V : Matˣ) (A J : Mat) (q : ZMod 4) (hj : J * J = -1) :
    Closes U V A J q ↔ A * J ^ q.val = -1 := by
  rw [Closes, closing_invariant, turn_mul_pi _ hj]

private theorem distinct (J : Mat) (h : J * J = -1) :
    (1 : Mat) ≠ -1 ∧ J ≠ 1 ∧ J ≠ -1 := by
  have hne : (1 : Mat) ≠ -1 := by
    intro he
    have hh := congrArg (fun M : Mat ↦ M 0 0) he
    norm_num at hh
  exact ⟨hne, fun e ↦ hne (by simpa [e] using h), fun e ↦ hne (by simpa [e] using h)⟩

theorem closes_scalar (U V : Matˣ) (J : Mat) (h : J * J = -1) (q : ZMod 4) :
    (Closes U V (-1) J q ↔ q = 0) ∧ (Closes U V 1 J q ↔ q = 2) := by
  obtain ⟨a,b,c⟩ := distinct J h
  rw [closes_iff _ _ _ _ _ h, closes_iff _ _ _ _ _ h]
  rcases (show ∀ q : ZMod 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by decide) q with rfl|rfl|rfl|rfl <;>
    norm_num [show (1 : ZMod 4).val = 1 by decide, show (2 : ZMod 4).val = 2 by decide, show (3 : ZMod 4).val = 3 by decide,
      pow_succ, h, a, b, c, Ne.symm a] <;> decide

/-- Reversing the ordered reference with the forward lift fixed negates
the answer. Even values are unchanged. -/
theorem closes_reverse (U V : Matˣ) (A J : Mat) (h : J * J = -1) (q : ZMod 4) :
    Closes U V A (-J) q ↔ Closes U V A J (-q) := by
  rw [closes_iff _ _ _ _ _ (by rw [neg_mul_neg, h]), closes_iff _ _ _ _ _ h]
  have power : (-J) ^ q.val = J ^ (-q).val := by
    rcases (show ∀ q : ZMod 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by decide) q with rfl|rfl|rfl|rfl
    · simp
    · change (-J) ^ 1 = J ^ 3
      rw [pow_one, pow_succ, sq, h, neg_one_mul]
    · change (-J) ^ 2 = J ^ 2
      rw [neg_sq]
    · change (-J) ^ 3 = J ^ 1
      rw [pow_one, pow_succ, neg_sq, sq, h, neg_one_mul, neg_neg]
  rw [power]

/-- Changing only the target coordinates by a sign makes the raw matrix
look like the opposite lift. The reverse map must change as well. -/
theorem raw_sign_control (J : Mat) (h : J * J = -1) :
    (↑(-1 : Matˣ) : Mat) * J * ↑(1 : Matˣ)⁻¹ = -J ∧
    Closes 1 (-1) J J 1 ∧ ¬ Closes 1 1 (-J) J 1 := by
  rw [closes_iff _ _ _ _ _ h, closes_iff _ _ _ _ _ h,
    show (1 : ZMod 4).val = 1 by decide, pow_one]
  refine ⟨by simp, h, ?_⟩
  rw [neg_mul, h, neg_neg]
  exact (distinct J h).1

/-- A reference copied from the forward matrix accepts one for both lifts. -/
theorem circular_control (U V : Matˣ) (J : Mat) (h : J * J = -1) :
    Closes U V J J 1 ∧ Closes U V (-J) (-J) 1 ∧ ¬ Closes U V (-J) J 1 := by
  have hn : -J * -J = -1 := by rw [neg_mul_neg, h]
  rw [closes_iff _ _ _ _ _ h, closes_iff _ _ _ _ _ hn, closes_iff _ _ _ _ _ h,
    show (1 : ZMod 4).val = 1 by decide, pow_one, pow_one]
  exact ⟨h, hn, by rw [neg_mul, h, neg_neg]; exact (distinct J h).1⟩

/-- The nonzero coordinate vectors are indexed by the winding cocycles used
in the actual torus cup table. -/
def windVector (e : Edge) : Fin 2 → ZMod 2 := ![a2f e, a2s e]

theorem close_product (e : Edge) (he : rl (X := TwoTorus) e v1 = rl e v0)
    (A : Parameter → Mat) (ca : Continuous A)
    (ha : ∀ d, Carries (A d) (productAxes (coords e d)))
    (u v : ℝ) (hu : u ^ 2 + v ^ 2 = 1) (U V : Matˣ) (q : ZMod 4) :
    Closes U V (A v1 * sharp (A v0)) (productReference (coords e v0) u v) q ↔
      q = if windVector e = 0 then 2 else productForm.q (windVector e) := by
  have hj := productReference_sq e v0 u v hu
  have htable : ∀ x y : ZMod 2, (if x + y = 0 then (2 : ZMod 4) else 0) =
      if (![x,y] : Fin 2 → ZMod 2) = 0 then 2 else productForm.q ![x,y] := by decide
  rw [product_return e he A ca ha, smul_mul_assoc, (ha v0).1, neg_one_zpow_eq_ite, windVector, ← htable]
  simp only [← ZMod.intCast_eq_zero_iff_even, Int.cast_add]
  split
  · rw [one_smul]
    exact (closes_scalar U V _ hj q).2
  · rw [neg_smul, one_smul]
    exact (closes_scalar U V _ hj q).1

/-- In rank one a nondegenerate polar form is forced. -/
theorem rank_one_polar (Q : Z4Quadratic (Fin 1)) : Q.B = (stdQuadratic 1).B := by
  have split : ∀ x : Fin 1 → ZMod 2, x = 0 ∨ x = 1 := by decide
  have nz : Q.B 1 1 ≠ 0 := by
    intro h
    apply one_ne_zero (α := Fin 1 → ZMod 2)
    apply Q.nondeg
    intro y
    rcases split y with rfl|rfl
    · rw [Q.B_symm, Q.B_zero_left]
    exact h
  funext x y
  rcases split x with rfl|rfl
  · rw [Q.B_zero_left, Z4Quadratic.B_zero_left]
  rcases split y with rfl|rfl
  · rw [Q.B_symm, Q.B_zero_left, (stdQuadratic 1).B_symm, Z4Quadratic.B_zero_left]
  exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ nz |>.trans (by decide)

/-- The same closing predicate reads the two opposite-sheet choices on
the projective model. The transverse triple is built without the forward lift. -/
theorem close_projective (l : Deck.Sign) {i j : S2} {p : RP2}
    (hp : p ∈ region i ∩ region j) (hop : sheet j p = -sheet i p)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R * Rᵀ = 1) (U V : Matˣ)
    (Q : Z4Quadratic (Fin 1)) :
    Closes U V (lifts l i j p) (transverseReference (sheet i p) R) (Q.q testVector) ↔
      Q = if R.det = 1 then candidate l else neg (candidate l) :=
  transverse_overlap_selects l hp hop R hR U V Q (rank_one_polar Q)

end
end SKEFTHawking.SurfaceAdapted
