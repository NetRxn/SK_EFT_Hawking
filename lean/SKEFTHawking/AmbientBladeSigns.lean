import SKEFTHawking.AmbientClifford

/-!
# Conjugation signs of real Clifford blades

The four ambient axes conjugate each ordered blade by signs determined by the
parities of its selected axes. These sign patterns distinguish all sixteen blades.
-/

namespace SKEFTHawking.AmbientPin

open ADW.FiniteGrassmannCoframe SurfaceComparison SurfacePinReturn
open CliffordAlgebra

noncomputable section

/-- The Clifford generator for a selected axis, or the identity for an omitted axis. -/
def bladeFactor (b : Fin 4 → Bool) (j : Fin 4) : CliffordAlgebra Q :=
  if b j then ι Q (e j) else 1

/-- The product of the selected Clifford generators in increasing axis order. -/
def blade (b : Fin 4 → Bool) : CliffordAlgebra Q :=
  bladeFactor b 0 * (bladeFactor b 1 * (bladeFactor b 2 * bladeFactor b 3))

private theorem bladeFactor_isUnit (b : Fin 4 → Bool) (j : Fin 4) :
    IsUnit (bladeFactor b j) := by
  by_cases h : b j
  · exact ⟨vectorUnit (e j) (q_e j), by simp [bladeFactor, h, vectorUnit]⟩
  · simp [bladeFactor, h]

/-- Every ordered blade has a nonzero matrix image, since its factors are units. -/
theorem reprCl_blade_ne_zero (b : Fin 4 → Bool) : reprCl (blade b) ≠ 0 := by
  have h : IsUnit (blade b) :=
    (bladeFactor_isUnit b 0).mul
      ((bladeFactor_isUnit b 1).mul ((bladeFactor_isUnit b 2).mul (bladeFactor_isUnit b 3)))
  exact (h.map reprCl).ne_zero

private def selectedAway (b : Fin 4 → Bool) (i j : Fin 4) : Bool :=
  if i = j then false else b j

/-- The sign bit records the parity of the selected axes different from the conjugating axis. -/
def signs (b : Fin 4 → Bool) (i : Fin 4) : Bool :=
  selectedAway b i 0 ^^ (selectedAway b i 1 ^^ (selectedAway b i 2 ^^ selectedAway b i 3))

private def scalarSign (s : Bool) : ℝ :=
  if s then -1 else 1

private theorem scalarSign_xor (s t : Bool) :
    scalarSign (s ^^ t) = scalarSign s * scalarSign t := by
  cases s <;> cases t <;> norm_num [scalarSign, Bool.xor]

private theorem conjugate_factor (b : Fin 4 → Bool) (i j : Fin 4) :
    gamma i * reprCl (bladeFactor b j) * gamma i =
      scalarSign (selectedAway b i j) • reprCl (bladeFactor b j) := by
  by_cases hb : b j
  · by_cases hij : i = j
    · subst j
      simp [bladeFactor, selectedAway, scalarSign, hb, repr_e, axis_sq]
    · simp [bladeFactor, selectedAway, scalarSign, hb, hij, repr_e,
        axis_anticommutes hij, neg_mul, mul_assoc, axis_sq]
  · simp [bladeFactor, selectedAway, scalarSign, hb, axis_sq]

private theorem conjugate_mul (i : Fin 4) (x y : Mat) (s t : Bool)
    (hx : gamma i * x * gamma i = scalarSign s • x)
    (hy : gamma i * y * gamma i = scalarSign t • y) :
    gamma i * (x * y) * gamma i = scalarSign (s ^^ t) • (x * y) := by
  calc
    gamma i * (x * y) * gamma i =
        (gamma i * x * gamma i) * (gamma i * y * gamma i) := by
      symm
      simp only [mul_assoc, ← mul_assoc (gamma i) (gamma i) (y * gamma i), axis_sq, one_mul]
    _ = scalarSign (s ^^ t) • (x * y) := by
      rw [hx, hy, scalarSign_xor, smul_mul_smul_comm]

/-- Conjugation by an ambient axis acts on each blade image by its parity sign. -/
theorem gamma_mul_reprCl_blade_mul_gamma (b : Fin 4 → Bool) (i : Fin 4) :
    gamma i * reprCl (blade b) * gamma i =
      (if signs b i then (-1 : ℝ) else 1) • reprCl (blade b) := by
  simp only [blade, map_mul]
  exact conjugate_mul i _ _ _ _ (conjugate_factor b i 0)
    (conjugate_mul i _ _ _ _ (conjugate_factor b i 1)
      (conjugate_mul i _ _ _ _ (conjugate_factor b i 2) (conjugate_factor b i 3)))

private theorem signs_involution (b : Fin 4 → Bool) (i : Fin 4) :
    signs (signs b) i = b i := by
  fin_cases i <;>
    cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
    simp [signs, selectedAway, h0, h1, h2, h3]

/-- The four conjugation signs determine the selected axes. -/
theorem signs_injective : Function.Injective signs := by
  intro b c h
  funext i
  rw [← signs_involution b i, h, signs_involution]

end

end SKEFTHawking.AmbientPin
