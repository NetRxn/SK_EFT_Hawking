/-
# Residues of integral central charges modulo 24

**What the definitions say.** `WittInvariant` is `ZMod 24`, and `WittClass` is the
integers modulo 24. They are not the Witt group of non-degenerate braided fusion
categories of Davydov, Müger, Nikshych and Ostrik, and no map to or from that group
is constructed: no category, Drinfeld center or Lagrangian algebra appears in this
file. In the theorems below "Witt-trivial" means divisible by 24, and "Witt class"
means residue class modulo 24. The two notions differ: the `E₈` level 1 state has
`c = 8`, which is not divisible by 24, and its category of anyons is trivial. The
results are statements about divisibility of integers.

**Contents.**

1. `WittInvariant`, the group `ZMod 24`, and the reduction
   `WittInvariant.fromChiralCentralCharge : ℤ →+ WittInvariant`.
2. `WittTrivial c`, which says that the residue of `c` is zero, that is `24 ∣ c`.
3. `WittEquivalent c c'`, which says that the residues agree, that is
   `24 ∣ c - c'`, and the quotient `WittClass` of `ℤ` by this relation, which is
   in bijection with `ZMod 24`.
4. `chiralCentralCharge_wittTrivial_iff_three_dvd_N_f`: `24 ∣ 8 N_f ↔ 3 ∣ N_f`,
   with the cases `N_f = 1, 2, 3`.
5. `stage5_chiralCentralCharge_witt_bridge`, which puts item 4 next to a statement
   on the audit verdict of `SymTFTAudit/Applicability.lean`.

Background: the condition `24 ∣ c` is the condition on a chiral conformal field
theory with one primary field and partition function invariant under `T` (for
`c = 24` see Schellekens, hep-th/9205072). For the Witt group of non-degenerate
braided fusion categories see Davydov, Müger, Nikshych and Ostrik, J. reine angew.
Math. 677 (2013) 135. Neither is formalized here.
-/
import SKEFTHawking.GenerationConstraint
import SKEFTHawking.SymTFTAudit.Applicability
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Group.TransferInstance

namespace SKEFTHawking.SymTFTAudit

/-! ## The Witt invariant. -/

/--
**The type `ZMod 24`**, used for the residue of an integral chiral central charge modulo 24.

It is not the Witt group of non-degenerate braided fusion categories
(Davydov, Müger, Nikshych and Ostrik), nor a quotient of it that has been constructed. The modular
relation `(S T)³ = exp(2πi c/8) S²` determines `c` modulo 8 (`GappedWalls.phase_eq_iff`) and nothing
finer: for every integer `m` there are data with one label (the vacuum) and `c = 8 m`
(`GappedWalls.rankOne_boundary`). So the residue modulo 24 is additional information about a chiral
theory. -/
def WittInvariant : Type := ZMod 24

instance : AddCommGroup WittInvariant := inferInstanceAs (AddCommGroup (ZMod 24))
instance : DecidableEq WittInvariant := inferInstanceAs (DecidableEq (ZMod 24))
instance : Fintype WittInvariant := inferInstanceAs (Fintype (ZMod 24))

/-- Reduction modulo 24 of an integer `c`. -/
def WittInvariant.fromChiralCentralCharge : ℤ →+ WittInvariant :=
  (Int.castRingHom (ZMod 24)).toAddMonoidHom

/-! ## Witt-triviality. -/

/-- **`WittTrivial c`**: the residue of `c` modulo 24 is zero, that is `24 ∣ c`
(`WittTrivial_iff_dvd`). It does not say that a braided fusion category is trivial in the Witt
group: `8` is not `WittTrivial`, and the `E₈` level 1 state has `c = 8` and no nontrivial anyons. -/
def WittTrivial (c : ℤ) : Prop :=
  WittInvariant.fromChiralCentralCharge c = 0

theorem WittTrivial_iff_dvd (c : ℤ) : WittTrivial c ↔ (24 : ℤ) ∣ c := by
  unfold WittTrivial WittInvariant.fromChiralCentralCharge WittInvariant
  show ((c : ZMod 24) : ZMod 24) = 0 ↔ (24 : ℤ) ∣ c
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd c 24)

/-! ## Witt-equivalence on integer chiral central charges. -/

/-- **`WittEquivalent c c'`**: the integers `c` and `c'` have the same residue modulo 24, that is
`24 ∣ c - c'` (`WittEquivalent_iff_dvd`). -/
def WittEquivalent (c c' : ℤ) : Prop :=
  WittInvariant.fromChiralCentralCharge c = WittInvariant.fromChiralCentralCharge c'

theorem WittEquivalent_iff_dvd (c c' : ℤ) :
    WittEquivalent c c' ↔ (24 : ℤ) ∣ (c - c') := by
  unfold WittEquivalent
  constructor
  · intro h
    have : WittInvariant.fromChiralCentralCharge (c - c') = 0 := by
      rw [map_sub, h, sub_self]
    exact (WittTrivial_iff_dvd (c - c')).mp this
  · intro h
    have hzero : WittInvariant.fromChiralCentralCharge (c - c') = 0 :=
      (WittTrivial_iff_dvd (c - c')).mpr h
    rw [map_sub] at hzero
    exact sub_eq_zero.mp hzero

theorem WittEquivalent_refl (c : ℤ) : WittEquivalent c c := rfl

theorem WittEquivalent_symm {c c' : ℤ} (h : WittEquivalent c c') :
    WittEquivalent c' c := h.symm

theorem WittEquivalent_trans {c c' c'' : ℤ}
    (h1 : WittEquivalent c c') (h2 : WittEquivalent c' c'') :
    WittEquivalent c c'' := h1.trans h2

/-- Congruence modulo 24 is an equivalence relation on `ℤ`. -/
theorem WittEquivalent_equivalence : Equivalence WittEquivalent :=
  ⟨WittEquivalent_refl, WittEquivalent_symm, WittEquivalent_trans⟩

/-- Witt-equivalence packaged as a Setoid (project-local; not a global
instance to avoid conflicts with other equivalence structures on `ℤ`). -/
def wittSetoid : Setoid ℤ where
  r := WittEquivalent
  iseqv := WittEquivalent_equivalence

/-! ## The residue of `8 N_f` -/

/-- **The residue of `8·N_f` modulo 24 is zero exactly when `3 ∣ N_f`.** This is
`generation_constraint_iff` of `GenerationConstraint.lean`, written in `ZMod 24`. It is a statement
about divisibility and not about the Witt group of braided fusion categories. -/
theorem chiralCentralCharge_wittTrivial_iff_three_dvd_N_f (N_f : ℕ) :
    WittTrivial (8 * (N_f : ℤ)) ↔ 3 ∣ N_f := by
  rw [WittTrivial_iff_dvd]
  constructor
  · intro h
    apply (SKEFTHawking.generation_constraint_iff N_f).mpr
    -- Cast the integer divisibility to natural divisibility
    rcases h with ⟨k, hk⟩
    -- 8 * N_f = 24 * k, with k : ℤ. Need 24 ∣ (8 * N_f) at ℕ.
    -- Since 8 * N_f ≥ 0 and 24 * k = 8 * N_f ≥ 0, k ≥ 0.
    have hk_nonneg : 0 ≤ k := by
      have : 0 ≤ 8 * (N_f : ℤ) := by positivity
      nlinarith
    refine ⟨k.toNat, ?_⟩
    have : (8 * N_f : ℤ) = 24 * k.toNat := by
      rw [hk, Int.toNat_of_nonneg hk_nonneg]
    exact_mod_cast this
  · intro h
    obtain ⟨k, hk⟩ := SKEFTHawking.div_3_n_implies_div_24_8n N_f h
    exact ⟨k, by exact_mod_cast hk⟩

/-! ## The cases `N_f = 3, 1, 2` -/

/-- `8·3 = 24` has residue zero modulo 24. -/
theorem standardModel_wittTrivial : WittTrivial (8 * (3 : ℤ)) := by
  rw [WittTrivial_iff_dvd]
  exact ⟨1, by norm_num⟩

/-- `8·1 = 8` has nonzero residue modulo 24. -/
theorem one_generation_not_wittTrivial : ¬ WittTrivial (8 * (1 : ℤ)) := by
  rw [WittTrivial_iff_dvd]
  intro h
  rcases h with ⟨k, hk⟩
  omega

/-- `8·2 = 16` has nonzero residue modulo 24. -/
theorem two_generations_not_wittTrivial : ¬ WittTrivial (8 * (2 : ℤ)) := by
  rw [WittTrivial_iff_dvd]
  intro h
  rcases h with ⟨k, hk⟩
  omega

/-! ## The audit verdict and the residues -/

/-- Three statements: `stage2Verdict` of `SymTFTAudit/Applicability.lean` satisfies
`chiralCentralChargeMod24Compatible`; the residue of `8·3` modulo 24 is zero; and the residue of
`8·N_f` is zero exactly when `3 ∣ N_f`.

The first says that one constructor of an enumeration, `PartiallyApplicable`, is not another,
`NotApplicable`. The second is the case `N_f = 3` of the third. Nothing relates the first to the
residues, and no Witt group, Drinfeld center or boundary enters. -/
theorem stage5_chiralCentralCharge_witt_bridge :
    chiralCentralChargeMod24Compatible stage2Verdict ∧
    WittTrivial (8 * (3 : ℤ)) ∧
    (∀ N_f : ℕ, WittTrivial (8 * (N_f : ℤ)) ↔ 3 ∣ N_f) :=
  ⟨stage2Verdict_instantiates_chiralCentralCharge,
   standardModel_wittTrivial,
   chiralCentralCharge_wittTrivial_iff_three_dvd_N_f⟩

/-! ## Additivity of the reduction modulo 24 -/

/-- Reduction modulo 24 is additive. Central charges add under stacking of theories, so the residue
modulo 24 does too. This is a property of `ℤ → ZMod 24` and not of a Witt group. -/
theorem wittInvariant_homomorphism_witness :
    ∀ c c' : ℤ,
      WittInvariant.fromChiralCentralCharge (c + c') =
        WittInvariant.fromChiralCentralCharge c +
          WittInvariant.fromChiralCentralCharge c' :=
  fun c c' => map_add WittInvariant.fromChiralCentralCharge c c'

/-- The statements of the sections above on residues modulo 24 together: the reduction is additive,
`24 ∣ 8·N_f ↔ 3 ∣ N_f`, and the cases `N_f = 3`, `1` and `2`. -/
theorem stage5_closure_summary :
    (∀ c c' : ℤ,
      WittInvariant.fromChiralCentralCharge (c + c') =
        WittInvariant.fromChiralCentralCharge c +
          WittInvariant.fromChiralCentralCharge c') ∧
    (∀ N_f : ℕ, WittTrivial (8 * (N_f : ℤ)) ↔ 3 ∣ N_f) ∧
    WittTrivial (8 * (3 : ℤ)) ∧
    ¬ WittTrivial (8 * (1 : ℤ)) ∧
    ¬ WittTrivial (8 * (2 : ℤ)) :=
  ⟨wittInvariant_homomorphism_witness,
   chiralCentralCharge_wittTrivial_iff_three_dvd_N_f,
   standardModel_wittTrivial,
   one_generation_not_wittTrivial,
   two_generations_not_wittTrivial⟩

/-! ## §6. The quotient of `ℤ` by congruence modulo 24

`WittClass` is the quotient of `ℤ` by `WittEquivalent`, and
`WittClass.toInvariant` is the bijection to `ZMod 24`. This is the group of
residues modulo 24 and not the Witt group of braided fusion categories, which is
not constructed in the library. -/

/-- The quotient of `ℤ` by `WittEquivalent`. Two integers have the same class exactly when
`24 ∣ c - c'` (`WittEquivalent_iff_dvd`). The quotient is the set of residues modulo 24, not the
Witt group of braided fusion categories. -/
def WittClass : Type := Quotient wittSetoid

/-- The class of an integer modulo 24. -/
def WittClass.mk (c : ℤ) : WittClass := Quotient.mk wittSetoid c

/-- The forward projection `WittClass → WittInvariant`. Well-defined because
`WittEquivalent` is precisely the kernel of `fromChiralCentralCharge`. -/
def WittClass.toInvariant : WittClass → WittInvariant :=
  Quotient.lift WittInvariant.fromChiralCentralCharge (fun _ _ h => h)

/-- The projection commutes with `mk`: `toInvariant (mk c) = fromChiralCentralCharge c`. -/
@[simp]
theorem WittClass.toInvariant_mk (c : ℤ) :
    WittClass.toInvariant (WittClass.mk c) =
      WittInvariant.fromChiralCentralCharge c := rfl

/-- `WittClass → ZMod 24` is injective. -/
theorem WittClass.toInvariant_injective :
    Function.Injective WittClass.toInvariant := by
  rintro ⟨a⟩ ⟨b⟩ h
  exact Quotient.sound h

/-- `WittClass → ZMod 24` is surjective. -/
theorem WittClass.toInvariant_surjective :
    Function.Surjective WittClass.toInvariant := by
  intro w
  -- ZMod 24 = Fin 24 with addition; w.val : Fin 24, so (w.val : ℤ) is an integer
  -- with fromChiralCentralCharge (w.val : ℤ) = w by ZMod's val_cast property.
  refine ⟨WittClass.mk ((w.val : ℕ) : ℤ), ?_⟩
  show WittInvariant.fromChiralCentralCharge ((w.val : ℕ) : ℤ) = w
  -- WittInvariant.fromChiralCentralCharge = Int.castRingHom (ZMod 24) as AddMonoidHom.
  -- For w : ZMod 24, (w.val : ℤ) cast back gives w.
  show ((((w.val : ℕ) : ℤ) : ZMod 24) : WittInvariant) = w
  show (((w.val : ℕ) : ℤ) : ZMod 24) = w
  rw [Int.cast_natCast]
  exact ZMod.natCast_zmod_val w

/-- `8·3` and `0` have the same class modulo 24. -/
theorem WittClass.standardModel_eq_zero :
    WittClass.mk (8 * 3) = WittClass.mk 0 := by
  apply Quotient.sound
  show WittEquivalent (8 * 3) 0
  rw [WittEquivalent_iff_dvd]
  decide

/-- `8·1` and `0` have different classes modulo 24. -/
theorem WittClass.one_generation_ne_zero :
    WittClass.mk (8 * 1) ≠ WittClass.mk 0 := by
  intro h
  have heq : WittEquivalent (8 * 1) 0 := Quotient.exact h
  rw [WittEquivalent_iff_dvd] at heq
  norm_num at heq

/-- `8·2` and `0` have different classes modulo 24. -/
theorem WittClass.two_generations_ne_zero :
    WittClass.mk (8 * 2) ≠ WittClass.mk 0 := by
  intro h
  have heq : WittEquivalent (8 * 2) 0 := Quotient.exact h
  rw [WittEquivalent_iff_dvd] at heq
  norm_num at heq

/-- The statements of this section together: `WittClass` is in bijection with `ZMod 24`, and among
`8·1`, `8·2` and `8·3` only the last has the class of `0`. -/
theorem stage5_quotient_closure_summary :
    Function.Injective WittClass.toInvariant ∧
    Function.Surjective WittClass.toInvariant ∧
    WittClass.mk (8 * 3) = WittClass.mk 0 ∧
    WittClass.mk (8 * 1) ≠ WittClass.mk 0 ∧
    WittClass.mk (8 * 2) ≠ WittClass.mk 0 :=
  ⟨WittClass.toInvariant_injective,
   WittClass.toInvariant_surjective,
   WittClass.standardModel_eq_zero,
   WittClass.one_generation_ne_zero,
   WittClass.two_generations_ne_zero⟩

/-! ## §7. The group structure on `WittClass`

`WittClass` gets an `AddCommGroup` instance from `ZMod 24` through the bijection
of §6. By construction the group is
isomorphic to `ZMod 24`. It is not the Witt group of braided fusion
categories. -/

/-- The §6 bijection bundled as an `Equiv`. -/
noncomputable def WittClass.equivInvariant : WittClass ≃ WittInvariant :=
  Equiv.ofBijective WittClass.toInvariant
    ⟨WittClass.toInvariant_injective, WittClass.toInvariant_surjective⟩

/-- `WittClass` inherits `AddCommGroup` structure via the §6 bijection
with `WittInvariant = ZMod 24`. The underlying operations are: addition
inherited from `ZMod 24` via the bijection; zero is the equivalence
class of `0 : ℤ`; negation is bijection-transported negation on
`ZMod 24`. -/
noncomputable instance : AddCommGroup WittClass :=
  WittClass.equivInvariant.addCommGroup

/-- `WittClass` has an additive commutative group structure, transported from `ZMod 24`. -/
theorem stage5_quotient_addCommGroup_witness :
    Nonempty (AddCommGroup WittClass) :=
  ⟨inferInstance⟩

end SKEFTHawking.SymTFTAudit
