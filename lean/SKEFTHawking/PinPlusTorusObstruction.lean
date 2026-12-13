import SKEFTHawking.SingularFundamentalClassExist
import SKEFTHawking.PinPlusTorusCup
import SKEFTHawking.PinPlusTorusSphere
import SKEFTHawking.PinPlusTorusRank
import SKEFTHawking.PinPlusTorusBasis
import SKEFTHawking.PinPlusAlternating
import SKEFTHawking.PinPlusKTAssemblyResiduals

/-!
# A torus obstruction for the bundled characteristic-pair carrier

Both refinements use the same smooth injection of the product torus into S⁴,
the genuine fundamental class and the actual mod-two cup form. The carrier
does not require the refinement to be induced by a tangential structure.
The contradiction applies to this carrier only.
-/

open scoped Manifold
namespace SKEFTHawking.PinPlusTorusObstruction
open PinPlusTorusCup PinPlusTorusSphere SingularFundamentalClass
open SingularCohomologyMod2 SingularHomologyMod2 SingularSphereAcyclic
open KummerHomologyT2 (TwoTorus)
variable {k : WithTop ℕ∞}

private theorem torusConnected : PathConnectedSpace (torusSM (k := k)).M := by
  letI : PathConnectedSpace ↑(Sph 1) := KummerHomologyT2.pathConnected_sph1
  exact KummerH0T4.pathConnectedSpace_prod (X := ↑(Sph 1)) (Y := ↑(Sph 1))

/-- The integral cross cycle reduces to the genuine mod-two fundamental class.
This strengthens the bundled surface-class field, which does not demand this equality. -/
theorem torus_cycle_fundamental :
    letI : T2Space (torusSM (k := k)).M := torusT2
    letI : PathConnectedSpace (torusSM (k := k)).M := torusConnected
    c = fundamentalClass (m := 0) (M := (torusSM (k := k)).M) := by
  letI : T2Space (torusSM (k := k)).M := torusT2
  letI : PathConnectedSpace (torusSM (k := k)).M := torusConnected
  let x := Classical.arbitrary (torusSM (k := k)).M
  let e := homologyTopEquivZMod2 (m := 0) x
  have hn : c ≠ 0 := by
    intro hc
    have h := ab
    rw [hc, map_zero] at h
    exact zero_ne_one h
  apply e.injective
  exact (show ∀ p q : ZMod 2, p ≠ 0 → q ≠ 0 → p = q by decide) _ _
    (e.map_ne_zero_iff.mpr hn) (e.map_ne_zero_iff.mpr (fundamentalClass_ne_zero (m := 0) x))

open PinPlusTorusBasis PinPlusAlternating PinPlusKTSpinSigmaStockElement
open PinPlusCharPairData PinPlusKTKernelSector T2TangentialBordism
open PinPlusCharPairBorTethered PinPlusKTExtension PinPlusKTAssemblyResiduals

private theorem witness (k : WithTop ℕ∞) :
    ∃ σ : CharPairStrBundled (𝓡 4) (sphere4SM (k := k)), Alt σ.q ∧ 0 < σ.n := by
  letI : T2Space (torusSM (k := k)).M := torusT2
  letI : PathConnectedSpace (torusSM (k := k)).M := torusConnected
  letI : Module.Finite (ZMod 2) (Cohomology TwoTorus 1) := PinPlusTorusRank.finite
  obtain ⟨e, he⟩ := basis_of_cups PinPlusTorusRank.le_two a b c aa ab ba bb
  have hf := torus_cycle_fundamental (k := k)
  rw [hf] at he
  exact ⟨onSphere (torusSM (k := k)) torusT2 emb embSmooth embInj
    (fundamentalClass (m := 0) (M := (torusSM (k := k)).M)) e he,
    alt_hyperbolic, Nat.zero_lt_succ 1⟩

variable (prov : CharPairWProviderPerOp (𝓡 4) k)
local notation "G" => T2DataBordismGrp (pinPlusCharPairData prov)

/-- A nonzero grade-four class of order two, for every provider. -/
theorem torus_order_two_brown_four :
    ∃ y : G, y + y = 0 ∧ charPairBrown prov y = 4 := by
  obtain ⟨σ, ha, hn⟩ := witness k
  exact four prov σ ha hn

/-- Even a non-injective additive lift through order sixteen is impossible. -/
theorem torus_brown_no_factor (f : G →+ ZMod 16) (p : ZMod 16 →+ ZMod 8) :
    p.comp f ≠ charPairBrown prov := by
  obtain ⟨σ, ha, hn⟩ := witness k
  exact no_factor prov σ ha hn f p

/-- The current bundled group cannot be cyclic of order sixteen at any regularity. -/
theorem torus_not_zmod16 : IsEmpty (G ≃+ ZMod 16) := by
  obtain ⟨σ, ha, hn⟩ := witness k
  exact no_equiv prov σ ha hn

/-- The two proposed geometric obligations cannot hold together. -/
theorem torus_not_reduces_of_nonsplit (hns : KTNonSplit prov) : ¬ KernelReducesToSpin prov := by
  obtain ⟨σ, ha, hn⟩ := witness k
  exact not_reduces prov σ ha hn hns

/-- In particular the canonical smooth instance cannot realize the target. -/
theorem smooth_torus_not_zmod16 :
    IsEmpty (T2DataBordismGrp (pinPlusCharPairData (residualProvK (↑(⊤ : ℕ∞)))) ≃+ ZMod 16) :=
  torus_not_zmod16 _

end SKEFTHawking.PinPlusTorusObstruction
