import SKEFTHawking.CharSurfacePDTransport
import SKEFTHawking.PinPlusKTSpinSigmaStockElement

/-!
# Realizing a hyperbolic enhancement on a surface inside the four-sphere

The cup table and the dimension bound determine an isometry. The ambient
characteristic identity follows independently from the vanishing of H²(S⁴).
-/

namespace SKEFTHawking.PinPlusTorusBasis
open SingularCohomologyMod2 SingularHomologyMod2 CharSurfacePDTransport
noncomputable section

abbrev F := ZMod 2

/-- Pairing against the opposite generators recovers both coordinates. -/
theorem basis_of_pairing {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (hd : Module.finrank F V ≤ 2) (P : V →ₗ[F] V →ₗ[F] F) (a b : V)
    (haa : P a a = 0) (hab : P a b = 1) (hba : P b a = 1) (hbb : P b b = 0) :
    ∃ e : V ≃ₗ[F] (Fin 2 → F), ∀ x y, hyperbolic2.B (e x) (e y) = P x y := by
  let r := (P b).prod (P a)
  have hr (s t : F) : r (s • a + t • b) = (s, t) := by
    simp [r, haa, hab, hba, hbb]
  have hs : Function.Surjective r := fun ⟨s, t⟩ ↦ ⟨_, hr s t⟩
  have hb := OrzechProperty.bijective_of_surjective_of_finrank_le r hs (by
    simpa [Module.finrank_prod] using hd)
  let e := (LinearEquiv.ofBijective r hb).trans (LinearEquiv.finTwoArrow F F).symm
  have hex (x : V) : ∃ s t : F, x = s • a + t • b :=
    ⟨(r x).1,(r x).2, hb.1 (hr _ _).symm⟩
  refine ⟨e, fun x y ↦ ?_⟩
  obtain ⟨s, t, rfl⟩ := hex x
  obtain ⟨u, v, rfl⟩ := hex y
  have he (l m : F) : e (l • a + m • b) = ![l, m] := by
    change (LinearEquiv.finTwoArrow F F).symm (r _) = _
    rw [hr]
    rfl
  rw [he, he]
  simp [hyperbolic2, haa, hab, hba, hbb]

/-- Read the full polar form from four evaluations and the dimension bound. -/
theorem basis_of_cups {T : TopCat} [Module.Finite F (Cohomology T 1)]
    (hd : Module.finrank F (Cohomology T 1) ≤ 2)
    (a b : Cohomology T 1) (c : Homology T 2)
    (haa : kroneckerH 2 (cupH a a) c = 0) (hab : kroneckerH 2 (cupH a b) c = 1)
    (hba : kroneckerH 2 (cupH b a) c = 1) (hbb : kroneckerH 2 (cupH b b) c = 0) :
    ∃ e : Cohomology T 1 ≃ₗ[F] (Fin 2 → F),
      ∀ x y, hyperbolic2.B (e x) (e y) = kroneckerH 2 (cupH x y) c := by
  let P : Cohomology T 1 →ₗ[F] Cohomology T 1 →ₗ[F] F :=
    { toFun := fun x ↦ ((kroneckerH 2).flip c).comp (cupH x)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  exact basis_of_pairing hd P a b haa hab hba hbb

open scoped Manifold
open PinPlusKTSpinSigmaStockElement PinPlusCharPairData BordismTheory SingularSphereAcyclic
open SphereWitnessTowerInt

variable {k : WithTop ℕ∞}

/-- Package a smooth injection with hyperbolic cup pairing on the chosen cycle. -/
def onSphere (T : SingularManifold.{0} PUnit.{1} k (𝓡 2)) (t2 : T2Space T.M)
    (f : T.M → (sphere4SM (k := k)).M) (hf : ContMDiff (𝓡 2) (𝓡 4) k f)
    (hi : Function.Injective f)
    (c : Homology (TopCat.of T.M) 2)
    (e : Cohomology (TopCat.of T.M) 1 ≃ₗ[F] (Fin 2 → F))
    (hp : ∀ a b, hyperbolic2.B (e a) (e b) = kroneckerH 2 (cupH a b) c) :
    CharPairStrBundled (𝓡 4) (sphere4SM (k := k)) where
  t2 := inferInstanceAs (T2Space SphereFour)
  cert := sphere4_hcert
  n := 2
  q := hyperbolic2
  surf := T
  surfT2 := t2
  emb := f
  embSmooth := hf
  embInj := hi
  surfClass := c
  basis := e
  hpolar := hp
  hchar := by
    intro _ _ a
    haveI : Subsingleton (Cohomology (TopCat.of (sphere4SM (k := k)).M) 2) :=
      inferInstanceAs (Subsingleton (Cohomology (Sph 4) 2))
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    simp

/-- The hyperbolic plane is alternating. -/
theorem alt_hyperbolic : ∀ x, hyperbolic2.B x x = 0 := by decide

end
end SKEFTHawking.PinPlusTorusBasis
