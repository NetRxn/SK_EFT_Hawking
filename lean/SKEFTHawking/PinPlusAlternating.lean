import SKEFTHawking.PinPlusKTKernelSector
import SKEFTHawking.BrownSurgeryReduction
/-!
# Alternating enhancements obstruct cyclic order sixteen

The current bundled pair remembers the polar pairing, but allows any translate
of its quadratic enhancement with that pairing. For a positive-dimensional
alternating form the difference of two such lifts has order two and Brown
grade four. This concerns the declared carrier, not classical Pin⁺ bordism.
-/

open scoped Manifold
namespace SKEFTHawking.PinPlusAlternating
open PinPlusCharPairData PinPlusKTKernelSector T2TangentialBordism
open PinPlusCharPairBorTethered BordismTheory TangentialDataBordism
open Brown Brown.Z4Quadratic PinPlusKTExtension RP4CharPairWitness
noncomputable section

variable {k : WithTop ℕ∞} {s : SingularManifold PUnit.{1} k (𝓡 4)}

/-- Translation changes only the enhancement. Its polar form is definitionally unchanged. -/
def twist (σ : CharPairStrBundled (𝓡 4) s) (w : Fin σ.n → ZMod 2) :
    CharPairStrBundled (𝓡 4) s :=
  { σ with q := σ.q.shift w }

/-- Alternation of the mod-two polar form. -/
def Alt {n : ℕ} (Q : Z4Quadratic (Fin n)) : Prop := ∀ x, Q.B x x = 0

/-- Alternation forces the enhancement to be even, so reversal fixes the pair. -/
theorem fixed {σ : CharPairStrBundled (𝓡 4) s} (ha : Alt σ.q) :
    charPairBundledRevStr σ = σ := by
  have he : neg σ.q = σ.q := by
    apply Z4Quadratic.ext
    funext x
    have h := σ.q.embed2_B_self x
    rw [ha x, show embed2 0 = 0 by decide, two_mul] at h
    exact neg_eq_of_add_eq_zero_right h.symm
  obtain ⟨⟨t2, cert, n, q⟩, surf, sT2, emb, es, ei, sc, b, hp, hc⟩ := σ
  simp only [charPairBundledRevStr, charPairRevStr]
  congr 1
  congr 1

/-- A positive-dimensional nonsingular alternating enhancement cannot vanish. -/
theorem value_two {n : ℕ} (Q : Z4Quadratic (Fin n)) (ha : Alt Q) (hn : 0 < n) :
    ∃ x, Q.q x = 2 := by
  by_contra! h
  have hz (x) : Q.q x = 0 := by
    have he := Q.embed2_B_self x
    rw [ha x] at he
    exact (show ∀ a : ZMod 4, a ≠ 2 → embed2 0 = 2 * a → a = 0 by decide) _ (h x) he
  have eq : (fun _ : Fin n ↦ (1 : ZMod 2)) = 0 := by
    apply Q.nondeg
    intro y
    have hxy := Q.refine' (fun _ ↦ 1) y
    rw [hz, hz, hz, zero_add, zero_add] at hxy
    exact embed2_injective (hxy.symm.trans (by decide))
  exact one_ne_zero (congrFun eq ⟨0, hn⟩ : (1 : ZMod 2) = 0)

variable (prov : CharPairWProviderPerOp (𝓡 4) k)
local notation "G" => T2DataBordismGrp (pinPlusCharPairData prov)

/-- Subtract two lifts of the same surface to isolate the Brown shift. -/
theorem four (σ : CharPairStrBundled (𝓡 4) s) (ha : Alt σ.q) (hn : 0 < σ.n) :
    ∃ y : G, y + y = 0 ∧ charPairBrown prov y = 4 := by
  obtain ⟨w, hw⟩ := value_two σ.q ha hn
  let a : G := T2DataBordismGrp.mk (pinPlusCharPairData prov) ⟨s,σ⟩
  let b : G := T2DataBordismGrp.mk (pinPlusCharPairData prov) ⟨s, twist σ w⟩
  have ha2 : a + a = 0 :=
    mk_add_self_eq_zero_of_revStr_fixed_T2 (pinPlusCharPairData prov) ⟨s,σ⟩ (fixed (σ := σ) ha)
  have hb2 : b + b = 0 :=
    mk_add_self_eq_zero_of_revStr_fixed_T2 (pinPlusCharPairData prov) ⟨s, twist σ w⟩ (fixed (σ := twist σ w) ha)
  refine ⟨a - b, by rw [sub_add_sub_comm, ha2, hb2, sub_zero], ?_⟩
  rw [map_sub]
  change σ.q.brown - (σ.q.shift w).brown = 4
  rw [← σ.q.brown_shift w, hw, add_sub_cancel_left]
  decide

/-- Every element of order dividing two in a cyclic group of order sixteen
is an eighth multiple and hence invisible to a mod-eight character. -/
theorem no_factor (σ : CharPairStrBundled (𝓡 4) s) (ha : Alt σ.q) (hn : 0 < σ.n)
    (f : G →+ ZMod 16) (p : ZMod 16 →+ ZMod 8) : p.comp f ≠ charPairBrown prov := by
  obtain ⟨y, hy, hb⟩ := four prov σ ha hn
  intro h
  have hd : f y + f y = 0 := by rw [← map_add, hy, map_zero]
  obtain ⟨t, ht⟩ :=
    (show ∀ i : ZMod 16, i + i = 0 → ∃ t : ZMod 16, i = 8 • t by decide) _ hd
  rw [← h, AddMonoidHom.comp_apply, ht, map_nsmul] at hb
  exact (show ∀ z : ZMod 8, 8 • z ≠ 4 by decide) _ hb

/-- An equivalence would give a factorization by transporting the Brown map. -/
theorem no_equiv (σ : CharPairStrBundled (𝓡 4) s) (ha : Alt σ.q) (hn : 0 < σ.n) :
    IsEmpty (G ≃+ ZMod 16) := by
  constructor
  intro e
  apply no_factor prov σ ha hn e.toAddMonoidHom ((charPairBrown prov).comp e.symm.toAddMonoidHom)
  ext x
  simp

/-- Under nonsplitting, subtracting four projective generators produces
a Brown-kernel element which does not double to zero. -/
theorem not_reduces (σ : CharPairStrBundled (𝓡 4) s) (ha : Alt σ.q) (hn : 0 < σ.n)
    (hns : KTNonSplit prov) : ¬ KernelReducesToSpin prov := by
  intro hred
  obtain ⟨y, hy, hb⟩ := four prov σ ha hn
  let g := ktRP4Class prov
  have hz : charPairBrown prov (y - 4 • g) = 0 := by
    rw [map_sub, map_nsmul, hb, charPairBrown_ktRP4Class]
    decide
  have h := KTKernelOrderTwo_of_reduces prov hred _ hz
  rw [sub_add_sub_comm, hy, ← add_smul, zero_sub, neg_eq_zero] at h
  exact hns h

end
end SKEFTHawking.PinPlusAlternating
