import SKEFTHawking.PinPlusKTKernelSector

/-!
# Signed projective length in the characteristic-pair bordism group

The Brown invariant takes the projective generator to one in `ZMod 8`. Its kernel therefore sees
only projective multiples of eight. Non-splitness excludes the zero multiple when representing
`ktKernelRep`, and eight positive copies attain the resulting bound. A rank-zero summand in a
shorter presentation must already represent `ktKernelRep`.
-/

open scoped Manifold
open SKEFTHawking.PinPlusCharPairData SKEFTHawking.RP4CharPairWitness
open SKEFTHawking.PinPlusCharPairBorTethered SKEFTHawking.T2TangentialBordism
open SKEFTHawking.PinPlusKTExtension SKEFTHawking.PinPlusKTKernelSector

namespace SKEFTHawking.PinPlusProjectiveLength

variable {k : WithTop ℕ∞}

/-- The Brown image detects precisely the residue of the projective coefficient modulo eight. -/
theorem brown_zsmul_rp4_eq_zero_iff (prov : CharPairWProviderPerOp (𝓡 4) k) (z : ℤ) :
    charPairBrown prov (z • ktRP4Class prov) = 0 ↔ (8 : ℤ) ∣ z := by
  rw [map_zsmul, charPairBrown_ktRP4Class, zsmul_one]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd z 8

/-- Every projective coefficient representing the designated kernel class is a multiple of eight. -/
theorem eight_dvd_of_zsmul_rp4_eq_kernelRep (prov : CharPairWProviderPerOp (𝓡 4) k) {z : ℤ}
    (h : z • ktRP4Class prov = ktKernelRep prov) : (8 : ℤ) ∣ z :=
  (brown_zsmul_rp4_eq_zero_iff prov z).mp (h.symm ▸ charPairBrown_ktKernelRep prov)

/-- Under non-splitness the coefficient has magnitude at least eight. -/
theorem eight_le_natAbs_of_zsmul_rp4_eq_kernelRep (prov : CharPairWProviderPerOp (𝓡 4) k)
    (hns : KTNonSplit prov) {z : ℤ}
    (h : z • ktRP4Class prov = ktKernelRep prov) : 8 ≤ z.natAbs := by
  have hz : z ≠ 0 := by
    rintro rfl
    exact hns (by simpa using h.symm)
  have hd : 8 ∣ z.natAbs :=
    Int.natAbs_dvd_natAbs.mpr (eight_dvd_of_zsmul_rp4_eq_kernelRep prov h)
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hd

private theorem signed_counts_eq_zsmul (prov : CharPairWProviderPerOp (𝓡 4) k) (n m : ℕ) :
    n • ktRP4Class prov - m • ktRP4Class prov = ((n : ℤ) - (m : ℤ)) • ktRP4Class prov := by
  rw [sub_zsmul, natCast_zsmul, natCast_zsmul, sub_eq_add_neg]

/-- For a word of `n` positive and `m` negative copies, its total length is at least eight. -/
theorem eight_le_signed_length_of_eq_kernelRep (prov : CharPairWProviderPerOp (𝓡 4) k)
    (hns : KTNonSplit prov) {n m : ℕ}
    (h : n • ktRP4Class prov - m • ktRP4Class prov = ktKernelRep prov) : 8 ≤ n + m := by
  rw [signed_counts_eq_zsmul] at h
  have hAbs := eight_le_natAbs_of_zsmul_rp4_eq_kernelRep prov hns h
  omega

/-- At the minimum signed length all eight copies have the same sign. -/
theorem signed_imbalance_at_eight (prov : CharPairWProviderPerOp (𝓡 4) k)
    (hns : KTNonSplit prov) {n m : ℕ} (hlen : n + m = 8)
    (h : n • ktRP4Class prov - m • ktRP4Class prov = ktKernelRep prov) :
    (n : ℤ) - (m : ℤ) = 8 ∨ (n : ℤ) - (m : ℤ) = -8 := by
  rw [signed_counts_eq_zsmul] at h
  have hAbs := eight_le_natAbs_of_zsmul_rp4_eq_kernelRep prov hns h
  omega

/-- Eight positive copies give an explicit representative at the lower bound. -/
theorem eight_zsmul_rp4_eq_kernelRep (prov : CharPairWProviderPerOp (𝓡 4) k) :
    (8 : ℤ) • ktRP4Class prov = ktKernelRep prov := by
  change ((8 : ℕ) : ℤ) • ktRP4Class prov = (8 : ℕ) • ktRP4Class prov
  rw [natCast_zsmul]

/-- With a rank-zero summand and fewer than eight signed copies, the Brown invariant forces the
projective imbalance to vanish. The rank-zero summand itself represents the designated kernel
class, even without non-splitness. -/
theorem emptySigma_eq_kernelRep_of_shorter_signed_length
    (prov : CharPairWProviderPerOp (𝓡 4) k) {n m : ℕ} (hlen : n + m < 8)
    {x : T2DataBordismGrp (pinPlusCharPairData prov)} (hx : EmptySigmaRepresentable prov x)
    (h : x + (n • ktRP4Class prov - m • ktRP4Class prov) = ktKernelRep prov) :
    x = ktKernelRep prov := by
  rw [signed_counts_eq_zsmul] at h
  have hb := congrArg (charPairBrown prov) h
  rw [map_add, emptySigmaRepresentable_in_kernel prov x hx, zero_add,
    charPairBrown_ktKernelRep] at hb
  have hd := (brown_zsmul_rp4_eq_zero_iff prov _).mp hb
  have hz : (n : ℤ) - (m : ℤ) = 0 := by omega
  simpa [hz] using h

end SKEFTHawking.PinPlusProjectiveLength
