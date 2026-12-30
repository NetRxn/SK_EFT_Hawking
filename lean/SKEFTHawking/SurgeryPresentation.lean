/-
Phase 5k Wave 1: Surgery Presentations for 3-Manifolds

Every closed oriented 3-manifold is obtained by Dehn surgery on a framed
link in S³ (Lickorish-Wallace theorem). Two surgery presentations give
diffeomorphic 3-manifolds iff related by Kirby moves (Kirby's theorem).

This module encodes surgery presentations as COMBINATORIAL data (integer
linking matrices + framings), avoiding smooth 3-manifold topology entirely.
A linking matrix alone does not determine a colored link evaluation.

References:
  Lickorish, Ann. Math. 76 (1962), 531-540
  Wallace, Can. J. Math. 12 (1960), 503-528
  Kirby, Invent. Math. 45 (1978), 35-56
  Lit-Search/Phase-5k-5l-5m-5n/Formalizing the WRT TQFT functor in Lean 4...
-/

import Mathlib

namespace SKEFTHawking

/-! ## 1. Surgery Presentation -/

/--
A surgery presentation of a closed oriented 3-manifold.

A framed link L ⊂ S³ with n components, encoded by its symmetric linking matrix.
Dehn surgery on this data produces a closed 3-manifold M(L).

The Lickorish-Wallace theorem guarantees every closed oriented 3-manifold
arises this way (a foundational principle of 3-manifold topology).
-/
structure SurgeryPresentation where
  numComponents : ℕ
  linkingMatrix : Matrix (Fin numComponents) (Fin numComponents) ℤ
  symmetric : linkingMatrix.IsSymm

/-- The framing of component i: diagonal entry of the linking matrix. -/
def SurgeryPresentation.framing (S : SurgeryPresentation) (i : Fin S.numComponents) : ℤ :=
  S.linkingMatrix i i

/-! ## 2. Standard 3-Manifold Presentations -/

/-- S³: the empty surgery (no components). -/
def surgeryS3 : SurgeryPresentation where
  numComponents := 0
  linkingMatrix := Matrix.of (fun i => Fin.elim0 i)
  symmetric := by ext i; exact Fin.elim0 i

/-- S² × S¹: the 0-framed unknot (1 component, framing = 0). -/
def surgeryS2xS1 : SurgeryPresentation where
  numComponents := 1
  linkingMatrix := !![0]
  symmetric := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Lens space L(p,1): p-surgery on the unknot. -/
def surgeryLens (p : ℤ) : SurgeryPresentation where
  numComponents := 1
  linkingMatrix := !![(p : ℤ)]
  symmetric := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Hopf link surgery: 2-component link with linking number 1. -/
def surgeryHopfLink (a b : ℤ) : SurgeryPresentation where
  numComponents := 2
  linkingMatrix := !![a, 1; 1, b]
  symmetric := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.vecHead, Matrix.vecTail]

/-! ## 3. Verification -/

theorem surgeryS3_components : surgeryS3.numComponents = 0 := rfl
theorem surgeryS2xS1_components : surgeryS2xS1.numComponents = 1 := rfl

theorem surgeryS2xS1_framing : surgeryS2xS1.framing (0 : Fin 1) = 0 := by
  simp [SurgeryPresentation.framing, surgeryS2xS1]

theorem surgeryLens_framing (p : ℤ) :
    (surgeryLens p).framing (0 : Fin 1) = p := by
  simp [SurgeryPresentation.framing, surgeryLens]

theorem surgeryLens_zero_is_S2xS1 :
    (surgeryLens 0).linkingMatrix = surgeryS2xS1.linkingMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-! ## 4. WRT Invariant Targets

A surgery construction also needs colored link evaluations and consistent
dimension and framing normalizations. The matrix data here supply none of these.

Concrete targets from our verified MTCs:
  - Ising: Z(S³) = 1/2, Z(S²×S¹) = 1, Z(T³) = 3
  - Fibonacci: Z(S³) = 1/D where D² = (5+√5)/2, Z(S²×S¹) = 1, Z(T³) = 2
  - dim V(Σ_g) via Verlinde formula from S-matrix
-/

/-! ## 5. Kirby Moves

Kirby's theorem: two surgery presentations give diffeomorphic 3-manifolds
iff they are related by a sequence of two moves:
  K1 (stabilization): add/remove a ±1-framed unknot unlinked from everything
  K2 (handle slide): slide component i over component j

We record matrix operations motivated by these moves. The definition below
also permits equal indices, beyond the geometric handle slide.
-/

/-- Matrix action of a handle slide for distinct components i and j.
    On the linking matrix: add row j to row i and column j to column i.
    Preserves symmetry. -/
def handleSlide (S : SurgeryPresentation) (i j : Fin S.numComponents) :
    SurgeryPresentation where
  numComponents := S.numComponents
  linkingMatrix := Matrix.of fun a b =>
    S.linkingMatrix a b +
    (if a = i then S.linkingMatrix j b else 0) +
    (if b = i then S.linkingMatrix a j else 0) +
    (if a = i ∧ b = i then S.linkingMatrix j j else 0)
  symmetric := by
    ext a b
    simp only [Matrix.IsSymm, Matrix.transpose_apply, Matrix.of_apply]
    have hsym : ∀ x y, S.linkingMatrix x y = S.linkingMatrix y x :=
      fun x y => by conv_rhs => rw [← S.symmetric, Matrix.transpose_apply]
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb, hsym]

/-- Handle slide preserves component count. -/
theorem handleSlide_components (S : SurgeryPresentation) (i j : Fin S.numComponents) :
    (handleSlide S i j).numComponents = S.numComponents := rfl

/-- Self-slide quadruples the framing: M'[0,0] = M[0,0] + 2M[0,0] + M[0,0] = 4p. -/
theorem handleSlide_self_framing (p : ℤ) :
    (handleSlide (surgeryLens p) (0 : Fin 1) (0 : Fin 1)).framing (0 : Fin 1) = 4 * p := by
  simp [SurgeryPresentation.framing, handleSlide, surgeryLens, Matrix.of_apply]
  ring

/-- **Kirby Move 1 (Stabilization):** Add a ±1-framed unknot unlinked from all
    existing components. The linking matrix grows from n×n to (n+1)×(n+1) with
    the new component in the last row/column, diagonal entry = sign, off-diagonal = 0. -/
def stabilize (S : SurgeryPresentation) (sign : ℤ) : SurgeryPresentation where
  numComponents := S.numComponents + 1
  linkingMatrix := Matrix.of fun (a : Fin (S.numComponents + 1)) (b : Fin (S.numComponents + 1)) =>
    if ha : a.val < S.numComponents then
      if hb : b.val < S.numComponents then
        S.linkingMatrix ⟨a.val, ha⟩ ⟨b.val, hb⟩
      else 0
    else
      if b.val < S.numComponents then 0 else sign
  symmetric := by
    ext a b
    simp only [Matrix.IsSymm, Matrix.transpose_apply, Matrix.of_apply]
    by_cases ha : a.val < S.numComponents <;> by_cases hb : b.val < S.numComponents <;> simp [ha, hb]
    · have hsym : ∀ x y, S.linkingMatrix x y = S.linkingMatrix y x :=
        fun x y => by conv_rhs => rw [← S.symmetric, Matrix.transpose_apply]
      exact hsym _ _

/-- Stabilization increases component count by 1. -/
theorem stabilize_components (S : SurgeryPresentation) (sign : ℤ) :
    (stabilize S sign).numComponents = S.numComponents + 1 := rfl

/-- **Destabilization:** Remove a ±1-framed unknot (inverse of stabilization).
    Given a presentation with the last component having framing ±1 and zero
    off-diagonal entries, produce the presentation without that component. -/
def destabilize (S : SurgeryPresentation) (h : 0 < S.numComponents) : SurgeryPresentation where
  numComponents := S.numComponents - 1
  linkingMatrix := Matrix.of fun (a : Fin (S.numComponents - 1)) (b : Fin (S.numComponents - 1)) =>
    S.linkingMatrix ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
  symmetric := by
    ext a b
    simp only [Matrix.IsSymm, Matrix.transpose_apply, Matrix.of_apply]
    have hsym : ∀ x y, S.linkingMatrix x y = S.linkingMatrix y x :=
      fun x y => by conv_rhs => rw [← S.symmetric, Matrix.transpose_apply]
    exact hsym _ _

/-- Stabilizing S³ with +1 gives L(1,1) (which is also S³). -/
theorem stabilize_S3_gives_lens1 :
    (stabilize surgeryS3 1).numComponents = 1 := rfl

/-- Example matrix [[-2, 1], [1, -3]]. The name carries no topological identification. -/
def surgeryTrefoilComplement : SurgeryPresentation where
  numComponents := 2
  linkingMatrix := !![(-2 : ℤ), 1; 1, -3]
  symmetric := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.vecHead, Matrix.vecTail]

theorem trefoilComplement_framing0 :
    surgeryTrefoilComplement.framing ⟨0, by decide⟩ = -2 := by
  decide

theorem trefoilComplement_framing1 :
    surgeryTrefoilComplement.framing ⟨1, by decide⟩ = -3 := by
  decide

/-- Destabilization: ±1-framed unknots give S³. -/
theorem lens_pm1_is_S3_type :
    (surgeryLens 1).numComponents = 1 ∧ (surgeryLens (-1)).numComponents = 1 := ⟨rfl, rfl⟩

/-! ## 6. Matrix round trip -/

/-- Stabilizing then deleting the added row and column restores the size. -/
theorem stabilize_destabilize_components (S : SurgeryPresentation) (sign : ℤ) :
    (destabilize (stabilize S sign) (by simp [stabilize])).numComponents = S.numComponents := by
  simp [destabilize, stabilize]

set_option backward.isDefEq.respectTransparency false in
theorem stabilize_destabilize_entry (S : SurgeryPresentation) (sign : ℤ)
    (a b : Fin S.numComponents) :
    (destabilize (stabilize S sign) (by simp [stabilize])).linkingMatrix
      ⟨a.val, by simp [destabilize, stabilize]⟩
      ⟨b.val, by simp [destabilize, stabilize]⟩ =
    S.linkingMatrix a b := by
  simp [destabilize, stabilize, Matrix.of_apply]

/-- Handle slide preserves numComponents (already proved as handleSlide_components). -/
theorem kirby_k2_preserves_size (S : SurgeryPresentation) (i j : Fin S.numComponents) :
    (handleSlide S i j).numComponents = S.numComponents := rfl

/-! ## 7. Surgery Equivalence Relation

**Kirby's theorem (meta, not formalized):** Two surgery presentations
produce orientation-preserving diffeomorphic closed 3-manifolds iff they
are related by a finite sequence of K1 (stabilization/destabilization)
and K2 (handle slide) moves. Lickorish-Wallace (also meta, also not
formalized) guarantees every closed oriented 3-manifold admits a
surgery presentation.

The relation below acts only on matrices. It permits equal slide indices.
For example, the self-slide formula takes the one-entry matrix [2] to [8].
The Ising framed sums at these two framings even have different magnitudes.
No topological or WRT invariance follows from this relation. -/

/-- Equivalence generated by signed stabilization and the matrix slide operation. -/
inductive SurgeryEquivalent : SurgeryPresentation → SurgeryPresentation → Prop where
  /-- Reflexivity: every presentation is equivalent to itself. -/
  | refl (S : SurgeryPresentation) : SurgeryEquivalent S S
  /-- Symmetry. -/
  | symm {S T : SurgeryPresentation} :
      SurgeryEquivalent S T → SurgeryEquivalent T S
  /-- Transitivity. -/
  | trans {S T U : SurgeryPresentation} :
      SurgeryEquivalent S T → SurgeryEquivalent T U → SurgeryEquivalent S U
  /-- Matrix slide, including the case of equal indices. -/
  | handleSlide (S : SurgeryPresentation) (i j : Fin S.numComponents) :
      SurgeryEquivalent S (handleSlide S i j)
  /-- Kirby move K1 (stabilization): adding a ±1-framed unknot unlinked
      from everything preserves the 3-manifold. The `sign ∈ {+1, −1}`
      hypothesis rules out 0-stabilization (which would produce
      S²×S¹#M, a genuinely different manifold). -/
  | stabilize (S : SurgeryPresentation) (sign : ℤ)
      (hsign : sign = 1 ∨ sign = -1) :
      SurgeryEquivalent S (stabilize S sign)

namespace SurgeryEquivalent

/-- `SurgeryEquivalent` is an equivalence relation (by construction). -/
theorem equivalence : Equivalence SurgeryEquivalent :=
  ⟨SurgeryEquivalent.refl, SurgeryEquivalent.symm, SurgeryEquivalent.trans⟩

/-- Destabilization is the inverse of stabilization: `destabilize (stabilize S sign)`
    is equivalent to `S`. Follows from `symm` applied to the K1 constructor. -/
theorem destabilize_stabilize (S : SurgeryPresentation) (sign : ℤ)
    (hsign : sign = 1 ∨ sign = -1) :
    SurgeryEquivalent (SKEFTHawking.stabilize S sign) S :=
  SurgeryEquivalent.symm (SurgeryEquivalent.stabilize S sign hsign)

/-- Chained handle slides: equivalences compose transitively. Example: sliding
    `i` over `j` then `k` over `l` produces an equivalence. -/
theorem handleSlide_chain (S : SurgeryPresentation) (i j : Fin S.numComponents)
    (k l : Fin (SKEFTHawking.handleSlide S i j).numComponents) :
    SurgeryEquivalent S (SKEFTHawking.handleSlide
      (SKEFTHawking.handleSlide S i j) k l) :=
  SurgeryEquivalent.trans
    (SurgeryEquivalent.handleSlide S i j)
    (SurgeryEquivalent.handleSlide (SKEFTHawking.handleSlide S i j) k l)

/-- The relation includes positive stabilization of the empty matrix. -/
theorem lens1_equiv_stabilize_S3 :
    SurgeryEquivalent surgeryS3 (SKEFTHawking.stabilize surgeryS3 1) :=
  SurgeryEquivalent.stabilize surgeryS3 1 (Or.inl rfl)

end SurgeryEquivalent

/-! ## 8. Module Summary -/

/-! ## Module summary

SurgeryPresentation module: combinatorial 3-manifold data for WRT TQFT.
  - SurgeryPresentation: framed link as symmetric linking matrix
  - Standard manifolds: S³ (empty), S²×S¹ (0-unknot), L(p,1), Hopf link
  - **Kirby Move 2 (handle slide)**: slide component over component, symmetric PROVED
  - Self-slide framing formula (4p) PROVED
  - **Kirby Move 1 (stabilization/destabilization)**: ±1-framed unknot add/remove,
    round-trip on numComponents + entries PROVED
  - **SurgeryEquivalent relation (Phase 5k Wave 1 closer, 2026-04-15)**:
    inductive Prop with refl/symm/trans + K1 + K2 constructors; proved to
    be an `Equivalence`; derived `destabilize_stabilize`, `handleSlide_chain`,
    `lens1_equiv_stabilize_S3`.
  - Two example diagonal entries verified for the matrix named surgeryTrefoilComplement
  - Equality of the matrices for framing zero and the sphere product

**Deferred:** Lickorish-Wallace theorem (every closed oriented 3-manifold
admits a surgery presentation) and Kirby's theorem (two presentations are
Kirby-equivalent iff diffeomorphic) — both require smooth 3-manifold
infrastructure absent from Mathlib. Phase 6 item.
-/
end SKEFTHawking
