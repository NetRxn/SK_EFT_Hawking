import SKEFTHawking.PinPlusKTPhiGNonSplit
import SKEFTHawking.PinPlusKTSphereProdP23Close

/-!
# Detecting the Kirby–Taylor kernel by a phase on representatives

At each fixed regularity, an evaluation on characteristic pairs descends if it respects the
actual Hausdorff bordisms. Its value on the kernel representative equals its eighth power on
ℝP⁴. An eighth power of −1 distinguishes this class from the empty manifold.
The geometric construction of such an invariant and its evaluation on ℝP⁴ remain inputs.
A phase supplied only on a cyclic label does not establish either of these facts.

The parameter `k : WithTop ℕ∞` distinguishes smooth (`↑(⊤ : ℕ∞)`) from analytic (`⊤`).
Each application uses the same regularity for the phase, the bordisms and the geometric row.
-/

open SKEFTHawking.BordismTheory SKEFTHawking.TangentialDataBordism
open SKEFTHawking.T2TangentialBordism SKEFTHawking.PinPlusCharPairData
open SKEFTHawking.RP4Manifold SKEFTHawking.RP4CharPairWitness
open SKEFTHawking.PinPlusKTAssemblyResiduals SKEFTHawking.PinPlusKTExtension
open SKEFTHawking.PinPlusKTKernelSector SKEFTHawking.PinPlusKTSpinPresentationRow
open SKEFTHawking.PinPlusKTSectorGeometricReduce SKEFTHawking.SpinSigmaRoute
open SKEFTHawking.PinPlusKTSphereProdBordism SKEFTHawking.PinPlusKTSphereProdP23Close

namespace SKEFTHawking.PinPlusKTPhaseDescent

noncomputable section

/-- Structured representatives for the tethered characteristic-pair relation. -/
abbrev Rep (k : WithTop ℕ∞) :=
  StrMfd (pinPlusCharPairData (residualProvK k)).toTangentialData

variable {k : WithTop ℕ∞}

/-- The representative used to define `ktRP4Class`, including its equatorial surface. -/
def rp4Rep : Rep k := ⟨rp4SM_k k, rp4CharPairK k⟩

/-- The descent laws. No unit norm or spectral interpretation is assumed. -/
structure SmoothPhase (k : WithTop ℕ∞) where
  eval : Rep k → ℂ
  empty : eval ⟨emptySM, (pinPlusCharPairData (residualProvK k)).emptyStr⟩ = 1
  union : ∀ p q : Rep k,
    eval ⟨p.1.sum q.1, (pinPlusCharPairData (residualProvK k)).sumStr p.2 q.2⟩ =
      eval p * eval q
  bordant : ∀ p q : Rep k,
    IsT2DataBordant (pinPlusCharPairData (residualProvK k)) p q → eval p = eval q

namespace SmoothPhase

/-- Descent turns disjoint union into multiplication, written additively in the codomain. -/
def descend (P : SmoothPhase k) :
    T2DataBordismGrp (pinPlusCharPairData (residualProvK k)) →+ Additive ℂ where
  toFun := Quot.lift (fun p ↦ Additive.ofMul (P.eval p))
    (fun p q h ↦ congrArg Additive.ofMul (P.bordant p q h))
  map_zero' := congrArg Additive.ofMul P.empty
  map_add' := by
    intro x y
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    exact congrArg Additive.ofMul (P.union p q)

variable (P : SmoothPhase k)

/-- Eight copies of ℝP⁴ evaluate to the eighth power of the single-copy phase. -/
theorem kernel_value :
    (P.descend (ktKernelRep (residualProvK k))).toMul = P.eval rp4Rep ^ 8 := by
  rw [ktKernelRep, map_nsmul, toMul_nsmul]
  rfl

/-- Even an arbitrary function of the Brown grade loses the signal on eight copies. -/
theorem pow_eight_eq_one_of_brown (f : ZMod 8 → ℂ)
    (hf : ∀ p : Rep k, P.eval p = f (charPairBrown (residualProvK k)
      (T2DataBordismGrp.mk (pinPlusCharPairData (residualProvK k)) p))) :
    P.eval rp4Rep ^ 8 = 1 := by
  have factor : ∀ x, (P.descend x).toMul = f (charPairBrown (residualProvK k) x) := by
    intro x
    induction x using Quot.ind with | _ p => exact hf p
  rw [← P.kernel_value, factor, charPairBrown_ktKernelRep]
  simpa using (factor 0).symm

/-- A negative sign on eight copies separates the kernel representative from the empty class. -/
theorem ktNonSplit (h : P.eval rp4Rep ^ 8 = -1) : KTNonSplit (residualProvK k) := by
  intro hzero
  rw [← P.kernel_value, hzero, map_zero] at h
  norm_num at h

/-- Conditional assembly. The manifold pin supplies the sphere-product bound via S² × D³.
The spin reduction, presentation, sphere-product realization and collapse remain explicit. -/
theorem kt_equiv_zmod16 (h : P.eval rp4Rep ^ 8 = -1)
    (hKRS : KernelReducesToSpin (residualProvK k))
    (row : SpinPresentationRow (residualProvK k))
    (hA : row.R.RealizesSphereProducts)
    (hs2s2 : row.R.s2s2.1 = sphereProdSM4 k)
    (hcol : RankZeroCollapsesToEmptySurf (residualProvK k)) :
    Nonempty (T2DataBordismGrp (pinPlusCharPairData (residualProvK k)) ≃+ ZMod 16) :=
  PinPlusKTPhiGNonSplit.kt_equiv_zmod16_of_row_of_nonSplit (residualProvK k) hKRS row hA
    (row.R.sphereProductBounds_of_bordant
      (hBbord_of_coboundary (residualProvK k) row.R.s2s2
        (sphereProdCoboundaryWAdm_sphereDisk_ofBase (residualProvK k) row.R.s2s2 hs2s2)))
    hcol (P.ktNonSplit h)

-- The analytic instance uses the repository's top-regularity provider.
example (P : SmoothPhase ⊤) (h : P.eval rp4Rep ^ 8 = -1) :
    KTNonSplit (residualProvK ⊤) :=
  P.ktNonSplit h

-- Specialize all inputs at C^∞, with no regularity transport.
example (P : SmoothPhase ↑(⊤ : ℕ∞)) (h : P.eval rp4Rep ^ 8 = -1)
    (hKRS : KernelReducesToSpin (residualProvK ↑(⊤ : ℕ∞)))
    (row : SpinPresentationRow (residualProvK ↑(⊤ : ℕ∞)))
    (hA : row.R.RealizesSphereProducts)
    (hs2s2 : row.R.s2s2.1 = sphereProdSM4 ↑(⊤ : ℕ∞))
    (hcol : RankZeroCollapsesToEmptySurf (residualProvK ↑(⊤ : ℕ∞))) :
    Nonempty (T2DataBordismGrp (pinPlusCharPairData (residualProvK ↑(⊤ : ℕ∞))) ≃+ ZMod 16) :=
  P.kt_equiv_zmod16 h hKRS row hA hs2s2 hcol

end SmoothPhase

end

end SKEFTHawking.PinPlusKTPhaseDescent
