import Mathlib
import SKEFTHawking.SurgeryPresentation

/-!
# The determinant of a surgery presentation

Slides of one component over a different one are congruences by integer matrices of
determinant 1, and stabilization multiplies the determinant by the sign ±1. Hence the
absolute value of the determinant of the linking matrix is an invariant of
`SurgeryEquivalent`. For a nonzero determinant it is the order of the first homology
of the surgered manifold (standard, not used or proved here).

The invariant separates the empty presentation of the three-sphere from the presentation of
the lens space L(4,1) by the unknot of framing 4. A relation that also allows a slide of a
component over itself identifies the two presentations, which is recorded here as a negative
control.

References (cited from memory): R. Kirby, Invent. Math. 45 (1978) 35;
R. Fenn and C. Rourke, Topology 18 (1979) 1. The results are standard and no novelty
is claimed. Not shown: that the two moves generate all diffeomorphisms (Kirby's
theorem), so an equality of determinants has no converse here.
-/

namespace SKEFTHawking

/-- The linking matrix of a stabilization is the block sum with the one-entry matrix
`(sign)`, up to the standard identification of the index types. -/
theorem stabilize_linkingMatrix (S : SurgeryPresentation) (sign : ℤ) :
    (stabilize S sign).linkingMatrix =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks S.linkingMatrix 0 0 !![sign]) := by
  have key : ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ),
      (Matrix.of fun (a : Fin (n + 1)) (b : Fin (n + 1)) =>
        if ha : a.val < n then
          if hb : b.val < n then B ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0
        else if b.val < n then 0 else sign) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B 0 0 !![sign]) := by
    intro n B
    ext a b
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
    obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
    rcases a with a | a <;> rcases b with b | b <;> simp
  exact key S.linkingMatrix

/-- A slide over a different component does not change the determinant. -/
theorem det_handleSlide (S : SurgeryPresentation) {i j : Fin S.numComponents} (hij : i ≠ j) :
    (handleSlide S i j).linkingMatrix.det = S.linkingMatrix.det := by
  obtain ⟨P, hP, h⟩ := handleSlide_exists_det_one_congr S hij
  have h' : (handleSlide S i j).linkingMatrix.det = (P * S.linkingMatrix * P.transpose).det :=
    congrArg Matrix.det h
  rw [h', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hP, one_mul, mul_one]

/-- Stabilization multiplies the determinant by the framing of the new component. -/
theorem det_stabilize (S : SurgeryPresentation) (sign : ℤ) :
    (stabilize S sign).linkingMatrix.det = S.linkingMatrix.det * sign := by
  rw [stabilize_linkingMatrix]
  refine (Matrix.det_reindex_self _ _).trans ?_
  rw [Matrix.det_fromBlocks_zero₂₁]
  simp

/-- **The absolute value of the determinant is an invariant of the surgery moves.** -/
theorem SurgeryEquivalent.natAbs_det_eq {S T : SurgeryPresentation}
    (h : SurgeryEquivalent S T) :
    S.linkingMatrix.det.natAbs = T.linkingMatrix.det.natAbs := by
  induction h with
  | refl S => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | handleSlide S i j hij => rw [det_handleSlide S hij]
  | stabilize S sign hsign =>
    rw [det_stabilize, Int.natAbs_mul]
    rcases hsign with rfl | rfl <;> simp

/-- The determinant of the lens presentation is its framing. -/
theorem det_surgeryLens (p : ℤ) : (surgeryLens p).linkingMatrix.det = p :=
  Matrix.det_fin_one_of p

/-- The empty linking matrix has determinant 1. -/
theorem det_surgeryS3 : surgeryS3.linkingMatrix.det = 1 :=
  Matrix.det_fin_zero

/-- Lens presentations whose framings have different absolute values are not related by
the surgery moves. -/
theorem surgeryLens_not_equivalent {p q : ℤ} (hpq : p.natAbs ≠ q.natAbs) :
    ¬ SurgeryEquivalent (surgeryLens p) (surgeryLens q) := fun h => hpq <| by
  simpa only [det_surgeryLens] using h.natAbs_det_eq

/-- Stabilizing the empty presentation gives the unknot with that framing. -/
theorem stabilize_surgeryS3 (sign : ℤ) : stabilize surgeryS3 sign = surgeryLens sign := by
  have key : ∀ (A B : Matrix (Fin 1) (Fin 1) ℤ) (hA : A.IsSymm) (hB : B.IsSymm), A = B →
      SurgeryPresentation.mk 1 A hA = SurgeryPresentation.mk 1 B hB := by
    rintro A B hA hB rfl
    rfl
  refine key _ _ (stabilize surgeryS3 sign).symmetric (surgeryLens sign).symmetric ?_
  ext a b
  fin_cases a; fin_cases b
  rfl

/-- **Which unknot surgeries give the empty presentation.** The `p`-framed unknot is
related to the empty presentation of the three-sphere by the surgery moves exactly when
`p = 1` or `p = -1`. -/
theorem surgeryS3_equivalent_surgeryLens_iff (p : ℤ) :
    SurgeryEquivalent surgeryS3 (surgeryLens p) ↔ p = 1 ∨ p = -1 := by
  constructor
  · intro h
    have h' := h.natAbs_det_eq
    rw [det_surgeryS3, det_surgeryLens] at h'
    omega
  · intro hp
    rw [← stabilize_surgeryS3]
    exact SurgeryEquivalent.stabilize surgeryS3 p hp

/-- **The empty presentation of the three-sphere is not related to the presentation of the
lens space L(4,1) by the unknot of framing 4.** -/
theorem surgeryS3_not_equivalent_surgeryLens_four :
    ¬ SurgeryEquivalent surgeryS3 (surgeryLens 4) := by
  rw [surgeryS3_equivalent_surgeryLens_iff]
  norm_num

/-- The same statement for the presentation of the sphere by the unknot of framing 1. -/
theorem surgeryLens_one_not_equivalent_four :
    ¬ SurgeryEquivalent (surgeryLens 1) (surgeryLens 4) :=
  surgeryLens_not_equivalent (by decide)

/-! ## Negative control: slides of a component over itself -/

/-- The slide formula with equal indices turns the `p`-framed unknot into the `4p`-framed
unknot, as presentations. -/
theorem handleSlide_self_surgeryLens (p : ℤ) :
    handleSlide (surgeryLens p) (0 : Fin 1) (0 : Fin 1) = surgeryLens (4 * p) := by
  have key : ∀ (A B : Matrix (Fin 1) (Fin 1) ℤ) (hA : A.IsSymm) (hB : B.IsSymm), A = B →
      SurgeryPresentation.mk 1 A hA = SurgeryPresentation.mk 1 B hB := by
    rintro A B hA hB rfl
    rfl
  refine key _ _ (handleSlide (surgeryLens p) (0 : Fin 1) (0 : Fin 1)).symmetric
    (surgeryLens (4 * p)).symmetric ?_
  ext a b
  fin_cases a; fin_cases b
  exact (handleSlide_self_framing p).trans (surgeryLens_framing (4 * p)).symm

/-- **Negative control.** Any equivalence relation that contains positive stabilization
and the slide formula for all index pairs, equal ones included, identifies the
three-sphere with the lens space L(4,1). The relation generated by these moves without
the condition i ≠ j is of this kind. By `surgeryS3_not_equivalent_surgeryLens_four`,
`SurgeryEquivalent` is not. -/
theorem surgeryS3_rel_surgeryLens_four_of_selfSlide
    {R : SurgeryPresentation → SurgeryPresentation → Prop} (hR : Equivalence R)
    (hstab : ∀ S, R S (stabilize S 1)) (hslide : ∀ S i j, R S (handleSlide S i j)) :
    R surgeryS3 (surgeryLens 4) := by
  have h₁ := hstab surgeryS3
  rw [stabilize_surgeryS3] at h₁
  have h₂ := hslide (surgeryLens 1) (0 : Fin 1) (0 : Fin 1)
  rw [handleSlide_self_surgeryLens] at h₂
  exact hR.trans h₁ h₂

end SKEFTHawking
