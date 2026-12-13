import SKEFTHawking.PinPlusTorusObstruction
import SKEFTHawking.PinPlusKTPhaseDescent
import SKEFTHawking.PinPlusSpectralResponse

/-!
# Spectral matching forces four distinct classes per Brown grade

Assume a phase which descends on the existing bundled carrier and whose
value on the projective representative g has eighth power −1. The torus
difference y has Brown grade four and doubles to zero. Consequently the
class z = 4g + y lies in the Brown kernel and doubles to 8g. The phase
of z has order four.

Either signed one-field match would imply this lower bound. We do not
construct descent or identify a physical field. The embedding below is
of sets. It gives neither a subgroup type nor an exact cardinality.
-/

namespace SKEFTHawking.SpectralKernel
open PinPlusKTPhaseDescent PinPlusKTAssemblyResiduals PinPlusKTExtension
open PinPlusCharPairData T2TangentialBordism PinPlusTorusObstruction PinPlusSpectralResponse

variable {k : WithTop ℕ∞}
local notation "G" => T2DataBordismGrp (pinPlusCharPairData (residualProvK k))
local notation "B" => charPairBrown (residualProvK k)

/-- Add the grade-four torus class to four copies of the projective generator. -/
theorem kernel_phase_square_neg_one (P : SmoothPhase k) (h : P.eval rp4Rep ^ 8 = -1) :
    ∃ z : G, B z = 0 ∧ (P.descend z).toMul ^ 2 = -1 := by
  obtain ⟨y, hy, hb⟩ := torus_order_two_brown_four (residualProvK k)
  let g := ktRP4Class (residualProvK k)
  refine ⟨4 • g + y, ?_, ?_⟩
  · rw [map_add, map_nsmul, hb, charPairBrown_ktRP4Class]
    decide
  · have he : (4 • g + y) + (4 • g + y) = ktKernelRep (residualProvK k) := by
      rw [add_add_add_comm, hy, add_zero, ← add_smul]
      rfl
    rw [pow_two]
    change (P.descend (4 • g + y) + P.descend (4 • g + y)).toMul = -1
    rw [← map_add, he, P.kernel_value, h]

/-- The first four multiples are distinct by their phase values alone. -/
theorem four_distinct_in_kernel (P : SmoothPhase k) (h : P.eval rp4Rep ^ 8 = -1) :
    ∃ f : Fin 4 → G, Function.Injective f ∧ ∀ i, B (f i) = 0 := by
  obtain ⟨z, hz, hsq⟩ := kernel_phase_square_neg_one P h
  have ho : orderOf (P.descend z).toMul = 4 := by
    apply orderOf_eq_prime_pow (p := 2) (n := 1)
    · rw [pow_one, hsq]
      norm_num
    · change (P.descend z).toMul ^ (2 * 2) = 1
      rw [pow_mul, hsq]
      norm_num
  refine ⟨fun i ↦ i.val • z, ?_, fun i ↦ by simp [hz]⟩
  intro i j hij
  have hs := congrArg (fun x ↦ (P.descend x).toMul) hij
  simp only [map_nsmul, toMul_nsmul] at hs
  exact Fin.ext (pow_injOn_Iio_orderOf (x := (P.descend z).toMul)
    (by rw [ho]; exact i.isLt) (by rw [ho]; exact j.isLt) hs)

/-- Each of the eight Brown fibers has at least four elements. -/
theorem four_per_grade (P : SmoothPhase k) (h : P.eval rp4Rep ^ 8 = -1) :
    ∃ e : (ZMod 8 × Fin 4) ↪ G, ∀ p, B (e p) = p.1 := by
  obtain ⟨f, hf, hb⟩ := four_distinct_in_kernel P h
  let section8 (x : ZMod 8) : G := x.val • ktRP4Class (residualProvK k)
  have hs (x : ZMod 8) : B (section8 x) = x := by
    unfold section8
    rw [map_nsmul, charPairBrown_ktRP4Class, nsmul_eq_mul, mul_one, ZMod.natCast_val, ZMod.cast_id]
  refine ⟨⟨fun p ↦ section8 p.1 + f p.2, ?_⟩, fun p ↦ ?grade⟩
  case grade =>
    change B (section8 p.1 + f p.2) = p.1
    rw [map_add, hs, hb, add_zero]
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  change section8 x + f i = section8 y + f j at h
  have eq := congrArg B h
  rw [map_add, map_add, hs, hs, hb, hb, add_zero, add_zero] at eq
  subst y
  exact Prod.ext rfl (hf (add_left_cancel h))

/-- Matching either signed spectrum forces at least 32 classes in this model. -/
theorem spectral_at_least_32 (P : SmoothPhase k) (l : Lift)
    (hrp : P.eval rp4Rep = oneFieldPhase l) : Nonempty ((ZMod 8 × Fin 4) ↪ G) :=
  ⟨(four_per_grade P (by rw [hrp, oneFieldPhase_pow_eight])).choose⟩

end SKEFTHawking.SpectralKernel
