import SKEFTHawking.SurfaceLiftOverlap

/-!
# Uniqueness of transport of an ambient Clifford frame

A continuous normalized lift of all four moving axes on a connected
parameter space is determined by its value at one point. We use the
bilinear pairing, so the ambiguity is a sign even for complex matrices.
-/

namespace SKEFTHawking.SurfaceAdapted
open SurfaceComparison SurfacePinReturn SurfaceDoubleLift ADW.SimplicialSelection
open ADW.FiniteGrassmannCoframe Matrix
noncomputable section

/-- One matrix over a four-frame in the ambient Clifford coordinates. -/
def Carries (A : Mat) (F : Fin 4 → Mat) : Prop :=
  A * sharp A = 1 ∧ ∀ i, sharp A * gamma i * A = F i

theorem Carries.sign {A B : Mat} {F : Fin 4 → Mat} (ha : Carries A F)
    (hb : Carries B F) : A = B ∨ A = -B := by
  have hA := ha.1
  have hB := hb.1
  have hi : sharp B * B = 1 := mul_eq_one_comm.mp hB
  have hn : A * sharp B * sharp (A * sharp B) = 1 := by
    rw [sharp_mul, sharp_involutive, mul_assoc, ← mul_assoc (sharp B), hi, one_mul, hA]
  have hs : A * sharp B = 1 ∨ A * sharp B = -1 := by
    apply ambient_rigidity [] _ hn
    intro i
    have h := (ha.2 i).trans (hb.2 i).symm
    change ((1 : Plane).det : ℂ) • _ = gamma i
    rw [det_one, Complex.ofReal_one, one_smul, sharp_mul, sharp_involutive,
      mul_assoc B, mul_assoc B, ← mul_assoc (sharp A * gamma i), h]
    simp only [mul_assoc, hB, mul_one]
    rw [← mul_assoc, hB, one_mul]
  rcases hs with h|h
  · left
    simpa only [mul_assoc, hi, mul_one, one_mul] using congrArg (· * B) h
  · right
    simpa only [mul_assoc, hi, mul_one, neg_mul, one_mul] using congrArg (· * B) h

/-- A single base value fixes the lift along the entire parameter space. -/
theorem carries_unique {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {A B : X → Mat} {F : X → Fin 4 → Mat} (ca : Continuous A) (cb : Continuous B)
    (ha : ∀ x, Carries (A x) (F x)) (hb : ∀ x, Carries (B x) (F x))
    {x₀ : X} (h : A x₀ = B x₀) : A = B := by
  have hopen : IsOpen {x | A x = B x} := by
    have he : {x | A x = B x} = {x | A x = -B x}ᶜ := by
      ext x
      change A x = B x ↔ A x ≠ -B x
      constructor
      · intro hx hn
        have hh := congrArg (fun m : Mat ↦ m * sharp (B x)) hn
        simp only [hx, neg_mul, (hb x).1] at hh
        have bad := congrArg (fun m : Mat ↦ m 0 0) hh
        norm_num at bad
      · exact (ha x).sign (hb x) |>.resolve_right
    rw [he]
    exact (isClosed_eq ca cb.neg).isOpen_compl
  have hcl : IsClopen {x | A x = B x} := ⟨isClosed_eq ca cb,hopen⟩
  have he := hcl.eq_univ (show {x | A x = B x}.Nonempty from ⟨x₀,h⟩)
  exact funext fun x ↦ show x ∈ {x | A x = B x} from he.symm ▸ Set.mem_univ x

/-- The endpoint multiplier agrees even when the two initial signs differ. -/
theorem carries_return {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {A B : X → Mat} {F : X → Fin 4 → Mat} (ca : Continuous A) (cb : Continuous B)
    (ha : ∀ x, Carries (A x) (F x)) (hb : ∀ x, Carries (B x) (F x))
    {s t : X} {z : ℂ} (he : B t = z • B s) : A t = z • A s := by
  rcases (ha s).sign (hb s) with h|h
  · rw [carries_unique ca cb ha hb h]
    exact he
  · have hn (x) : Carries (-B x) (F x) := by
      obtain ⟨hn,hg⟩ := hb x
      have neg (Y : Mat) : sharp (-Y) = -sharp Y := by simp [sharp]
      constructor
      · rw [neg, neg_mul_neg, hn]
      · intro i
        rw [neg, neg_mul, neg_mul_neg, hg]
    rw [carries_unique ca cb.neg ha hn h]
    simp only [Pi.neg_apply, he, smul_neg]

end
end SKEFTHawking.SurfaceAdapted
