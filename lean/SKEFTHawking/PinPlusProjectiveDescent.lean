import SKEFTHawking.PinPlusKTKernelSpinRoute

/-!
# Strict descent modulo the projective class

On the characteristic-pair bordism group, a rank drop up to a signed multiple of the
projective class yields a rank-zero remainder. For a Brown-zero input the correction
is a multiple of eight projective classes. Removing that correction needs a second
hypothesis, a rank-zero representative for the eight itself.

The converse identifies the combined assumptions with kernel reduction. Both geometric
inputs remain open. Rank zero here refers to the enhancement and does not assert emptiness
of the underlying surface.
-/

open scoped Manifold
open SKEFTHawking.PinPlusCharPairData SKEFTHawking.PinPlusWAdmPinned
open SKEFTHawking.PinPlusCharPairBorTethered
open SKEFTHawking.T2TangentialBordism SKEFTHawking.TangentialDataBordism
open SKEFTHawking.PinPlusKTExtension SKEFTHawking.PinPlusKTKernelSector
open SKEFTHawking.PinPlusKTKernelSpinRoute

namespace SKEFTHawking.PinPlusProjectiveDescent

variable {k : WithTop ℕ∞} (prov : CharPairWProviderPerOp (𝓡 4) k)

/-- Every positive-rank representative admits a lower-rank remainder after subtracting
some signed multiple of the projective class. The equality is in the bordism group. -/
def StrictProjectiveDescent : Prop :=
  ∀ p : StrMfd (pinPlusCharPairData prov).toTangentialData, 0 < p.2.n →
    ∃ q : StrMfd (pinPlusCharPairData prov).toTangentialData, q.2.n < p.2.n ∧
      ∃ z : ℤ, T2DataBordismGrp.mk (pinPlusCharPairData prov) p =
        T2DataBordismGrp.mk (pinPlusCharPairData prov) q + z • ktRP4Class prov

/-- Descent alone gives a rank-zero remainder for every representative, of any Brown grade. -/
theorem normalForm (hd : StrictProjectiveDescent prov)
    (p : StrMfd (pinPlusCharPairData prov).toTangentialData) :
    ∃ q : StrMfd (pinPlusCharPairData prov).toTangentialData, IsSpinSectorStr prov q ∧
      ∃ z : ℤ, T2DataBordismGrp.mk (pinPlusCharPairData prov) p =
        T2DataBordismGrp.mk (pinPlusCharPairData prov) q + z • ktRP4Class prov := by
  induction p using WellFounded.induction
      (measure (fun p : StrMfd (pinPlusCharPairData prov).toTangentialData ↦ p.2.n)).wf with
  | h p ih =>
    rcases Nat.eq_zero_or_pos p.2.n with hp | hp
    · exact ⟨p, hp, 0, by rw [zero_smul, add_zero]⟩
    obtain ⟨r, hr, z, hz⟩ := hd p hp
    obtain ⟨q, hq, w, hw⟩ := ih r hr
    exact ⟨q, hq, w + z, by rw [hz, hw, add_assoc, add_zsmul]⟩

/-- Disjoint union preserves rank-zero representability because the ranks add. -/
theorem emptySigmaRepresentable_add {x y : T2DataBordismGrp (pinPlusCharPairData prov)}
    (hx : EmptySigmaRepresentable prov x) (hy : EmptySigmaRepresentable prov y) :
    EmptySigmaRepresentable prov (x + y) := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  refine ⟨⟨p.1.sum q.1, (pinPlusCharPairData prov).sumStr p.2 q.2⟩, ?_, rfl⟩
  change p.2.n + q.2.n = 0
  exact Nat.add_eq_zero_iff.mpr ⟨hp, hq⟩

/-- A signed multiple of a rank-zero class is represented by zero or the original class. -/
theorem emptySigmaRepresentable_zsmul {x : T2DataBordismGrp (pinPlusCharPairData prov)}
    (hx : EmptySigmaRepresentable prov x) (z : ℤ) : EmptySigmaRepresentable prov (z • x) := by
  have h2 : (2 : ℤ) • x = 0 := by
    rw [two_zsmul]
    exact emptySigmaRepresentable_two_torsion prov x hx
  rcases zsmul_of_two_torsion x h2 z with h | h
  · rw [h]
    exact emptySigmaRepresentable_zero prov
  · rwa [h]

/-- In a kernel class with rank-zero remainder, Brown detects divisibility of the signed
coefficient by eight. No non-splitting or bound on the kernel is needed. -/
theorem eight_dvd_of_remainder {x : T2DataBordismGrp (pinPlusCharPairData prov)}
    (hx : EmptySigmaRepresentable prov x) {z : ℤ}
    (h : charPairBrown prov (x + z • ktRP4Class prov) = 0) : (8 : ℤ) ∣ z := by
  rw [map_add, emptySigmaRepresentable_in_kernel prov x hx, zero_add, map_zsmul,
    charPairBrown_ktRP4Class, zsmul_eq_mul, mul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact h

/-- Conditional kernel reduction. The rank-zero witness for eight projective classes is
used only after descent and the Brown divisibility test. -/
theorem kernelReducesToSpin_of_descent (h8 : EmptySigmaRepresentable prov (ktKernelRep prov))
    (hd : StrictProjectiveDescent prov) : KernelReducesToSpin prov := by
  intro x hx
  induction x using Quot.ind with
  | _ p =>
    change charPairBrown prov (T2DataBordismGrp.mk (pinPlusCharPairData prov) p) = 0 at hx
    change EmptySigmaRepresentable prov (T2DataBordismGrp.mk (pinPlusCharPairData prov) p)
    obtain ⟨q, hq, z, hz⟩ := normalForm prov hd p
    rw [hz] at hx ⊢
    have hq' : EmptySigmaRepresentable prov (T2DataBordismGrp.mk (pinPlusCharPairData prov) q) :=
      ⟨q, hq, rfl⟩
    obtain ⟨m, rfl⟩ := eight_dvd_of_remainder prov hq' hx
    rw [mul_comm, mul_zsmul]
    exact emptySigmaRepresentable_add prov hq' (emptySigmaRepresentable_zsmul prov h8 m)

/-- Kernel reduction already supplies a single-step descent to rank zero by subtracting
a lift of the Brown grade. Thus the two hypotheses together retain the full kernel problem. -/
theorem kernelReducesToSpin_iff_descent :
    KernelReducesToSpin prov ↔
      EmptySigmaRepresentable prov (ktKernelRep prov) ∧ StrictProjectiveDescent prov := by
  refine ⟨fun h ↦ ⟨h _ (charPairBrown_ktKernelRep prov), ?_⟩,
    fun ⟨h8, hd⟩ ↦ kernelReducesToSpin_of_descent prov h8 hd⟩
  intro p hp
  let x := T2DataBordismGrp.mk (pinPlusCharPairData prov) p
  let z : ℤ := (charPairBrown prov x).val
  have hz : charPairBrown prov (x - z • ktRP4Class prov) = 0 := by
    rw [map_sub, map_zsmul, charPairBrown_ktRP4Class, zsmul_eq_mul, mul_one]
    simp [z]
  obtain ⟨q, hq, heq⟩ := h _ hz
  exact ⟨q, lt_of_eq_of_lt hq hp, z, by rw [heq, sub_add_cancel]⟩

end SKEFTHawking.PinPlusProjectiveDescent
