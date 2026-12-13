import SKEFTHawking.PinPlusTorusObstruction
import SKEFTHawking.PinPlusKTPhaseDescent
import SKEFTHawking.PinPlusKTSphereProdCohomology
import SKEFTHawking.PinEnhancementTorsor
import SKEFTHawking.RP4CharSurfaceSmithNat

/-!
# Ambient changes of a surface enhancement

Test the variation suggested by Kirby–Taylor, §5 and §6 (pp. 216–218).
For a fixed pair and a chosen refinement we act through restriction of ambient
degree-one cohomology. This models the change of a refinement. It neither
distinguishes its initial value nor constructs an induced Pin⁻ structure.
The final results state the obstruction on the existing unrestricted carrier.
-/

open scoped Manifold
namespace SKEFTHawking.PinPlusAmbientOrbit
open PinPlusCharPairData SingularCohomologyMod2 SingularCohomologyFunctoriality
open SingularHomologyMod2 SingularSphereAcyclic PinPlusKTSpinSigmaStockElement
open PinPlusKTSphereProdCohomology RP4CharPairWitness RP4CharSurfacePushforward
open RP4CharSurfaceSmithNat RP2IntersectionForm Brown Brown.Z4Quadratic BordismTheory
noncomputable section

variable {k : WithTop ℕ∞} {s : SingularManifold PUnit.{1} k (𝓡 4)}

/-- Pull back along the given injection and use the stored surface coordinates. -/
def restriction (σ : CharPairStrBundled (𝓡 4) s) :
    Cohomology (TopCat.of s.M) 1 →ₗ[ZMod 2] (Fin σ.n → ZMod 2) :=
  σ.basis.toLinearMap.comp (cohomologyPullback
    (⟨σ.emb, σ.embSmooth.continuous⟩ : C(↑(TopCat.of σ.surf.M), ↑(TopCat.of s.M))) 1)

/-- No ambient degree-one change is available on S⁴. -/
theorem sphere_zero (σ : CharPairStrBundled (𝓡 4) (sphere4SM (k := k))) :
    restriction σ = 0 := by
  haveI : Subsingleton (Homology (Sph 4) 1) :=
    subsingleton_of_forall_eq 0 (SingularSphereMiddle.sphere_homology_one 4 (by decide))
  haveI : Subsingleton (Cohomology (TopCat.of (sphere4SM (k := k)).M) 1) :=
    subsingleton_cohomology_of_homology (X := Sph 4) 0
  apply LinearMap.ext
  intro x
  rw [Subsingleton.elim x 0, map_zero]
  rfl

/-- The equatorial restriction sends the ambient generator to the only nonzero vector. -/
theorem rp4_one (k : WithTop ℕ∞) :
    restriction (rp4CharPairK k) (RP4CohomologyLadder.xpow 1) = (1 : Fin 1 → ZMod 2) := by
  change rp2H1EquivFun (cohomologyPullback embRP2C 1 (RP4CohomologyLadder.xpow 1)) = _
  rw [cruxPullbackGen]
  have hn : rp2H1EquivFun xRP2 ≠ 0 := rp2H1EquivFun.map_ne_zero_iff.mpr xRP2_ne_zero
  exact (show ∀ v : Fin 1 → ZMod 2, v ≠ 0 → v = 1 by decide) _ hn

/-- Translate the chosen enhancement by an ambient class restricted to the surface. -/
def ambient (σ : CharPairStrBundled (𝓡 4) s) (x : Cohomology (TopCat.of s.M) 1) :=
  σ.q.shift (restriction σ x)

/-- In intrinsic coordinates the change evaluates the actual cup pairing. -/
theorem ambient_formula (σ : CharPairStrBundled (𝓡 4) s)
    (x : Cohomology (TopCat.of s.M) 1) (b : Cohomology (TopCat.of σ.surf.M) 1) :
    (ambient σ x).q (σ.basis b) = σ.q.q (σ.basis b) + embed2
      (kroneckerH 2 (cupH (cohomologyPullback
        (⟨σ.emb, σ.embSmooth.continuous⟩ : C(↑(TopCat.of σ.surf.M), ↑(TopCat.of s.M))) 1 x) b)
        σ.surfClass) := by
  rw [← σ.hpolar]
  rfl

/-- Every chosen starting enhancement on S⁴ has a singleton orbit. -/
theorem fixed_sphere (σ : CharPairStrBundled (𝓡 4) (sphere4SM (k := k)))
    (x : Cohomology (TopCat.of (sphere4SM (k := k)).M) 1) : ambient σ x = σ.q := by
  simp [ambient, sphere_zero]

/-- The translation used in the torus obstruction lies outside this orbit. -/
theorem sphere_excludes (σ : CharPairStrBundled (𝓡 4) (sphere4SM (k := k)))
    (ha : PinPlusAlternating.Alt σ.q) (hn : 0 < σ.n) :
    ∃ w, σ.q.q w = 2 ∧ σ.q.shift w ∉ Set.range (ambient σ) := by
  obtain ⟨w, hw⟩ := PinPlusAlternating.value_two σ.q ha hn
  refine ⟨w, hw, ?_⟩
  rintro ⟨x, hx⟩
  have h : w = 0 := PinTorsor.shift_left_injective σ.q
    (hx.symm.trans ((fixed_sphere σ x).trans σ.q.shift_zero.symm))
  rw [h, σ.q.q_zero] at hw
  contradiction

/-- The nonzero restriction exchanges the signed projective enhancements. -/
theorem rp4_reverse (k : WithTop ℕ∞) :
    ambient (rp4CharPairK k) (RP4CohomologyLadder.xpow 1) =
      (charPairBundledRevStr (rp4CharPairK k)).q := by
  unfold ambient
  rw [rp4_one]
  change (stdQuadratic 1).shift 1 = neg (stdQuadratic 1)
  apply Z4Quadratic.ext
  funext x
  exact (show ∀ y, ((stdQuadratic 1).shift 1).q y = (neg (stdQuadratic 1)).q y by decide) x

/-- Every refinement of the projective polar form occurs in the ambient orbit. -/
theorem rp4_exhausts (k : WithTop ℕ∞) (Q : Z4Quadratic (Fin 1))
    (hQ : Q.B = (stdQuadratic 1).B) :
    Q ∈ Set.range (ambient (rp4CharPairK k)) := by
  obtain ⟨w, hw⟩ := PinTorsor.exists_shift_of_B_eq (Q₁ := stdQuadratic 1) (Q₂ := Q) hQ.symm
  rcases (show ∀ w : Fin 1 → ZMod 2, w = 0 ∨ w = 1 by decide) w with rfl | rfl
  · exact ⟨0, by unfold ambient; rw [map_zero]; exact hw⟩
  · exact ⟨RP4CohomologyLadder.xpow 1, by unfold ambient; rw [rp4_one]; exact hw⟩

open PinPlusKTPhaseDescent PinPlusKTAssemblyResiduals PinPlusKTKernelSector
open T2TangentialBordism PinPlusTorusObstruction

/-- The analytic target of the historical assembly, distinct from C∞. -/
theorem analytic_torus_not_zmod16 :
    IsEmpty (T2DataBordismGrp (pinPlusCharPairData (residualProvK ⊤)) ≃+ ZMod 16) :=
  torus_not_zmod16 _

/-- A descended phase with negative eighth power rules out the old reduction. -/
theorem negative_eighth_excludes_reduction (P : SmoothPhase k)
    (h : P.eval rp4Rep ^ 8 = -1) : ¬ KernelReducesToSpin (residualProvK k) :=
  torus_not_reduces_of_nonsplit _ (P.ktNonSplit h)

/-- No descended phase squares to a function of Brown detecting grade four.
This does not assume that all phases factor through Brown. -/
theorem no_brown_square_root (P : SmoothPhase k) (f : ZMod 8 → ℂ) (hf : f 4 ≠ 1) :
    ¬ ∀ x, (P.descend x).toMul ^ 2 = f (charPairBrown (residualProvK k) x) := by
  obtain ⟨y, hy, hb⟩ := torus_order_two_brown_four (residualProvK k)
  intro h
  apply hf
  rw [← hb, ← h, pow_two]
  change (P.descend y + P.descend y).toMul = 1
  rw [← map_add, hy, map_zero]
  rfl

end
end SKEFTHawking.PinPlusAmbientOrbit
