import SKEFTHawking.BocksteinIntegralLift

namespace SKEFTHawking.IntegralBockstein

open SKEFTHawking.BocksteinIntegralLift
open SKEFTHawking.SingularCohomologyInt
  (redC redC_apply redCₗ redC_coboundary redH redH_mk redKer_coe)

abbrev IC (X : TopCat) (n : ℕ) := SingularCohomologyInt.SingularCochainInt X n
abbrev FC (X : TopCat) (n : ℕ) := SingularCohomologyMod2.SingularCochain X n
noncomputable abbrev dI (X : TopCat) (n : ℕ) := SingularCohomologyInt.coboundaryₗ X n
noncomputable abbrev dF (X : TopCat) (n : ℕ) := SingularCohomologyMod2.coboundaryₗ X n
noncomputable abbrev IZ (X : TopCat) (n : ℕ) := LinearMap.ker (dI X n)
noncomputable abbrev FZ (X : TopCat) (n : ℕ) := LinearMap.ker (dF X n)
abbrev IH (X : TopCat) (n : ℕ) := SingularCohomologyInt.Cohomology X n
abbrev FH (X : TopCat) (n : ℕ) := SingularCohomologyMod2.Cohomology X n

variable {X : TopCat} {n : ℕ}

private theorem dI_dI (f : IC X n) : dI X (n + 1) (dI X n f) = 0 :=
  SingularCohomologyInt.coboundary_comp_coboundary X n f

private theorem red_sub (f g : IC X n) :
    redC X n (f - g) = redC X n f - redC X n g :=
  (redCₗ X n).map_sub f g

private theorem red_add (f g : IC X n) :
    redC X n (f + g) = redC X n f + redC X n g :=
  (redCₗ X n).map_add f g

private theorem red_d (f : IC X n) :
    redC X (n + 1) (dI X n f) = dF X n (redC X n f) :=
  redC_coboundary X n f

private theorem two_cancel {f g : IC X n}
    (h : (2 : ℤ) • f = (2 : ℤ) • g) : f = g := by
  funext σ
  have hσ := congrFun h σ
  change 2 * f σ = 2 * g σ at hσ
  omega

private theorem lift_even (f : IC X n) (hf : redC X n f = 0) :
    ∃ w : IC X n, (2 : ℤ) • w = f := by
  refine ⟨fun σ => f σ / 2, ?_⟩
  funext σ
  have hσ : ((f σ : ℤ) : ZMod 2) = 0 := congrFun hf σ
  have hd : (2 : ℤ) ∣ f σ := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hσ
  change 2 * (f σ / 2) = f σ
  exact Int.mul_ediv_cancel' hd

private theorem red_two (w : IC X n) : redC X n ((2 : ℤ) • w) = 0 := by
  funext σ
  simp only [redC_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Pi.zero_apply]
  rw [show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]

private theorem two_bock (a : FC X n) (ha : dF X n a = 0) :
    (2 : ℤ) • bockLiftInt a = dI X n (liftInt a) := by
  funext σ
  exact two_mul_bockLiftInt a ha σ

/-- First canary: the halved integral coboundary is an integral cocycle. -/
theorem bockLiftInt_cocycle (a : FC X n) (ha : dF X n a = 0) :
    dI X (n + 1) (bockLiftInt a) = 0 := by
  apply two_cancel
  calc (2 : ℤ) • dI X (n + 1) (bockLiftInt a)
      = dI X (n + 1) ((2 : ℤ) • bockLiftInt a) :=
        ((dI X (n + 1)).map_smul _ _).symm
    _ = dI X (n + 1) (dI X n (liftInt a)) := by rw [two_bock a ha]
    _ = (2 : ℤ) • (0 : IC X (n + 1 + 1)) := by rw [dI_dI, smul_zero]

private theorem bock_zero : bockLiftInt (0 : FC X n) = 0 := by
  apply two_cancel
  rw [two_bock _ (map_zero (dF X n))]
  have hl : liftInt (0 : FC X n) = 0 := by
    funext σ
    simp [liftInt]
  rw [hl, map_zero, smul_zero]

/-- Difference of Bocksteins when the difference of mod-2 cocycles has a
closed integral lift. This includes when the difference is a coboundary. -/
private theorem diff_of_closed_lift (a a' : FC X n)
    (ha : dF X n a = 0) (ha' : dF X n a' = 0)
    (v : IC X n) (hv : redC X n v = a - a') (hvc : dI X n v = 0) :
    ∃ w : IC X n, dI X n w = bockLiftInt a - bockLiftInt a' := by
  have hred : redC X n (liftInt a - liftInt a' - v) = 0 := by
    rw [red_sub, red_sub, redC_liftInt, redC_liftInt, hv, sub_self]
  obtain ⟨w, hw⟩ := lift_even _ hred
  refine ⟨w, two_cancel ?_⟩
  calc (2 : ℤ) • dI X n w = dI X n ((2 : ℤ) • w) :=
        ((dI X n).map_smul _ _).symm
    _ = dI X n (liftInt a - liftInt a' - v) := congrArg (dI X n) hw
    _ = dI X n (liftInt a) - dI X n (liftInt a') - dI X n v := by rw [map_sub, map_sub]
    _ = (2 : ℤ) • (bockLiftInt a - bockLiftInt a') := by
      rw [hvc, sub_zero, smul_sub, two_bock a ha, two_bock a' ha']

private theorem bock_sub_boundary (a a' : FC X n)
    (ha : dF X n a = 0) (ha' : dF X n a' = 0)
    (h : a - a' ∈ SingularCohomologyMod2.coboundaryRange X n) :
    bockLiftInt a - bockLiftInt a' ∈ SingularCohomologyInt.coboundaryRange X (n + 1) := by
  cases n with
  | zero =>
      rw [show SingularCohomologyMod2.coboundaryRange X 0 = ⊥ from rfl, Submodule.mem_bot] at h
      rw [sub_eq_zero.mp h, sub_self]
      exact Submodule.zero_mem _
  | succ m =>
      obtain ⟨b, hb⟩ := h
      have hred : redC X (m + 1) (dI X m (liftInt b)) = a - a' := by
        rw [red_d, redC_liftInt, hb]
      exact diff_of_closed_lift a a' ha ha' _ hred (dI_dI _)

private theorem bock_add_boundary (a b : FC X n)
    (ha : dF X n a = 0) (hb : dF X n b = 0) :
    bockLiftInt (a + b) - (bockLiftInt a + bockLiftInt b) ∈
      SingularCohomologyInt.coboundaryRange X (n + 1) := by
  have hab : dF X n (a + b) = 0 := by rw [map_add, ha, hb, zero_add]
  have hred : redC X n (liftInt (a + b) - (liftInt a + liftInt b)) = 0 := by
    rw [red_sub, red_add, redC_liftInt, redC_liftInt, redC_liftInt, sub_self]
  obtain ⟨w, hw⟩ := lift_even _ hred
  refine ⟨w, two_cancel ?_⟩
  calc (2 : ℤ) • dI X n w = dI X n ((2 : ℤ) • w) :=
        ((dI X n).map_smul _ _).symm
    _ = dI X n (liftInt (a + b) - (liftInt a + liftInt b)) := congrArg (dI X n) hw
    _ = dI X n (liftInt (a + b)) - (dI X n (liftInt a) + dI X n (liftInt b)) := by
      rw [map_sub, map_add]
    _ = (2 : ℤ) • (bockLiftInt (a + b) - (bockLiftInt a + bockLiftInt b)) := by
      rw [smul_sub, smul_add, two_bock _ hab, two_bock a ha, two_bock b hb]

noncomputable def bockRep (a : FZ X n) : IZ X (n + 1) :=
  ⟨bockLiftInt a.1, bockLiftInt_cocycle a.1 a.2⟩

/-- The integral connecting map on classes. Defined also at degree zero,
where the quotient by incoming boundaries is by bottom. -/
noncomputable def betaFun (x : FH X n) : IH X (n + 1) := by
  refine Quotient.liftOn' x
    (fun a : FZ X n => Submodule.Quotient.mk (bockRep a)) ?_
  rintro a a' hrel
  rw [Submodule.quotientRel_def] at hrel
  simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
    AddSubgroupClass.coe_sub] at hrel
  change (Submodule.Quotient.mk _ : _ ⧸ _) = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
    AddSubgroupClass.coe_sub]
  exact bock_sub_boundary a.1 a'.1 a.2 a'.2 hrel

@[simp] theorem betaFun_mk (a : FZ X n) :
    betaFun (Submodule.Quotient.mk a) = Submodule.Quotient.mk (bockRep a) := rfl

private theorem betaFun_zero : betaFun (0 : FH X n) = 0 := by
  rw [show (0 : FH X n) = Submodule.Quotient.mk (0 : FZ X n) from
    (Submodule.Quotient.mk_zero _).symm, betaFun_mk]
  change (Submodule.Quotient.mk _ : _ ⧸ _) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  change bockLiftInt (0 : FC X n) ∈ SingularCohomologyInt.coboundaryRange X (n + 1)
  rw [bock_zero]
  exact Submodule.zero_mem _

private theorem betaFun_add (x y : FH X n) : betaFun (x + y) = betaFun x + betaFun y := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  show betaFun (Submodule.Quotient.mk (a + b)) =
    betaFun (Submodule.Quotient.mk a) + betaFun (Submodule.Quotient.mk b)
  rw [betaFun_mk, betaFun_mk, betaFun_mk]
  change (Submodule.Quotient.mk _ : _ ⧸ _) = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
  erw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
  change bockLiftInt (a.1 + b.1) - (bockLiftInt a.1 + bockLiftInt b.1) ∈
    SingularCohomologyInt.coboundaryRange X (n + 1)
  exact bock_add_boundary a.1 b.1 a.2 b.2

noncomputable def betaZ (X : TopCat) (n : ℕ) : FH X n →+ IH X (n + 1) where
  toFun := betaFun
  map_zero' := betaFun_zero
  map_add' := betaFun_add

@[simp] theorem betaZ_mk (a : FZ X n) :
    betaZ X n (Submodule.Quotient.mk a) = Submodule.Quotient.mk (bockRep a) := rfl

theorem two_smul_betaZ (x : FH X n) : (2 : ℕ) • betaZ X n x = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [two_nsmul, betaZ_mk]
  change (Submodule.Quotient.mk _ : _ ⧸ _) + Submodule.Quotient.mk _ = 0
  erw [← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
  change bockLiftInt a.1 + bockLiftInt a.1 ∈ LinearMap.range (dI X n)
  refine ⟨liftInt a.1, ?_⟩
  rw [← two_bock a.1 a.2, two_smul]

theorem betaZ_redH (y : IH X n) : betaZ X n (redH X n y) = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change betaZ X n (redH X n (SingularCohomologyInt.Cohomology.mk X n z)) = 0
  rw [redH_mk]
  change betaZ X n (Submodule.Quotient.mk (SingularCohomologyInt.redKer X n z)) = 0
  rw [betaZ_mk]
  change (Submodule.Quotient.mk _ : _ ⧸ _) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  change bockLiftInt (redC X n z.1) ∈ LinearMap.range (dI X n)
  have ha : dF X n (redC X n z.1) = 0 :=
    (SingularCohomologyInt.redKer X n z).2
  obtain ⟨w, hw⟩ := diff_of_closed_lift (redC X n z.1) 0 ha (map_zero _)
    z.1 (by rw [sub_zero]) z.2
  rw [bock_zero, sub_zero] at hw
  exact ⟨w, hw⟩

/-- The true lifting obstruction, not merely a necessary mod-2 test. -/
theorem betaZ_eq_zero_iff (x : FH X n) :
    betaZ X n x = 0 ↔ ∃ y : IH X n, redH X n y = x := by
  constructor
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    intro h
    rw [betaZ_mk] at h
    change (Submodule.Quotient.mk _ : _ ⧸ _) = 0 at h
    rw [Submodule.Quotient.mk_eq_zero] at h
    change bockLiftInt a.1 ∈ LinearMap.range (dI X n) at h
    obtain ⟨w, hw⟩ := h
    let v : IC X n := liftInt a.1 - (2 : ℤ) • w
    have hv : dI X n v = 0 := by
      dsimp [v]
      rw [map_sub, map_smul, hw, two_bock a.1 a.2, sub_self]
    let z : IZ X n := ⟨v, hv⟩
    refine ⟨SingularCohomologyInt.Cohomology.mk X n z, ?_⟩
    rw [redH_mk]
    change (Submodule.Quotient.mk _ : _ ⧸ _) = Submodule.Quotient.mk _
    apply congrArg
    apply Subtype.ext
    change redC X n v = a.1
    dsimp [v]
    rw [red_sub, redC_liftInt, red_two, sub_zero]
  · rintro ⟨y, rfl⟩
    exact betaZ_redH y

/-- The existing Sq1 operation is only defined at positive input degree. -/
theorem redH_betaZ (x : FH X (n + 1)) :
    redH X (n + 1 + 1) (betaZ X (n + 1) x) = SingularBockstein.Sq1 x := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [betaZ_mk, SingularBockstein.Sq1_apply]
  change redH X (n + 1 + 1) (SingularCohomologyInt.Cohomology.mk _ _ (bockRep a)) = _
  rw [redH_mk]
  change (Submodule.Quotient.mk _ : _ ⧸ _) = Submodule.Quotient.mk _
  apply congrArg
  apply Subtype.ext
  exact (Sq1cochain_eq_redC_bockLiftInt a.1 a.2).symm

theorem Sq1_redH_zero (y : IH X (n + 1)) :
    SingularBockstein.Sq1 (redH X (n + 1) y) = 0 := by
  rw [← redH_betaZ, betaZ_redH, map_zero]

theorem Sq1_Sq1_zero (x : FH X (n + 1)) :
    SingularBockstein.Sq1 (SingularBockstein.Sq1 x) = 0 := by
  rw [← redH_betaZ (X := X) x]
  exact Sq1_redH_zero _

end SKEFTHawking.IntegralBockstein
