import SKEFTHawking.A1ExtAllDegrees
import SKEFTHawking.SpinZ4Resolution

/-!
# Derived `Ext` of the Spin-`ℤ₄` module over `A(1)`

For the module `Mtw` of `SpinZ4Homotopy`, which is `F₂[a]·U` with `Sq¹(aⁱU) = i·aⁱ⁺¹U` and
`Sq²(aⁱU) = (C(i,2) + 1)·aⁱ⁺²U`, Mathlib's derived `Ext s` into the trivial module `F₂` is the space
of all functions to `F₂` on the generators of homological degree `s` of an explicit minimal free
resolution (`derivedExtEquiv`). It is infinite-dimensional, because the generators of a given
homological degree lie in infinitely many stems.

## Stems

The generators carry an internal degree that the differential preserves (`d_mem_Hdeg`), and the
stem is the internal degree minus the homological degree. For every homological degree:

* `stem_mod_four`: every generator lies in a stem congruent to `0` or `1` modulo `4`. In
  particular there is none in stem `6` (`no_stem_six`).
* `stem_five_iff`, `existsUnique_stem_five`, `no_stem_five_of_four_le`: stem `5` has exactly one
  generator in each homological degree `0, 1, 2, 3` and none above.
* `stem_five_h0_tower`: the four are joined by coefficients `Sq¹` in the differential, which is the
  way multiplication by `h₀` appears in a minimal resolution.
* `stem_four_iff`, `stem_four_h0_tower`: stem `4` has exactly one generator in each homological
  degree `≥ 2`, joined by coefficients `Sq¹` without end.
* `no_stem_five_trivial`: by comparison, the resolution of `F₂` itself in `A1PeriodicResolution`
  has no generator in stem `5`.

* `finrank_stem_five`, `finrank_stem_six`, `finrank_stem_four`: the same as dimensions of
  `gradedHom s t`, the maps of internal degree `t` from the resolution to `F₂`. The resolution is
  minimal, so the coboundary is zero (`coboundary_eq_zero`) and these spaces are the bigraded `Ext`
  as computed from this resolution.

## What this gives for the Adams spectral sequence

In stems `t - s < 8` this is the `E₂` page for `MSpin ∧ Σ⁻²RP^∞₂` (Anderson–Brown–Peterson and change
of rings; cited). An Adams differential lowers the stem by one, so none reaches stem `5`, because
stem `6` is empty. For those leaving stem `5`, argue by induction on the page `r`. If no earlier
differential left stem `5`, then stem `4` of `E_r` is that of `E₂`, since stem `3` is empty too, so
`h₀` is injective on it. `d_r` commutes with `h₀`, and `h₀⁴` kills stem `5`, so `d_r` vanishes there.
This is an argument on paper: no spectral sequence is formalized.

## Scope

* The algebra is `A1op`. In the basis `E` its product is the standard Milnor product
  (`E 1 * E 2 = E 3`, that is `Sq¹Sq² = Sq³`), so left `A1op`-modules are left `A(1)`-modules in the
  usual convention. The name comes from `A1sub`, whose matrix product is the reverse one.
* Mathlib's derived `Ext` is ungraded. `derivedExtEquiv` alone does not see the stems, and as a bare
  isomorphism of infinite-dimensional spaces it says little; the information is in the resolution
  and in `gradedHom`. No bigraded derived functor is defined.
* No Yoneda product is defined; the `h₀` towers are statements about coefficients of `d`.
* No topology is formalized. To reach `Ω₅^{Spin-ℤ₄} ≅ ℤ₁₆` one must also cite: the identification
  with `π₅(MSpin ∧ Σ⁻²RP^∞₂)`; the identification of the `E₂` page above; convergence to the
  2-completion; that `h₀` detects multiplication by `2`; and the absence of odd torsion and of a free
  part. Campbell (arXiv:1708.04264, §7.8) obtains `ℤ₁₆` from the same Adams spectral sequence,
  computing `Ext` by a long exact sequence instead of this resolution. Tachikawa and Yonekura
  (arXiv:1805.02772, §3.4) use the Smith homomorphism and an Atiyah–Hirzebruch bound.
-/

namespace SKEFTHawking.A1.SpinZ4

open CategoryTheory CategoryTheory.Abelian SKEFTHawking.A1 SKEFTHawking.A1.Derived Finsupp Gen
open SKEFTHawking.A1.Periodic (E coordA coordA_E extFirstOfProjective shiftOfProjective)

-- One membership tactic runs over many generator patterns, and `omega` is unused in some.
set_option linter.unusedTactic false

attribute [local instance] Derived.instHasExtModuleCatA1op Derived.instModuleA1opF2
  Derived.instSMulCommClassA1opF2

/-- `Mtw` as an object of the module category. -/
noncomputable abbrev twistedModule : ModuleCat.{0} A1op := ModuleCat.of A1op Mtw

/-! ## The resolution as module maps between the degree pieces -/

/-- The generators of homological degree `s`. -/
abbrev GenS (s : ℕ) : Type := ↥{g : Gen | sdeg g = s}

/-- The free module `P s` on the generators of degree `s`. A type of its own, so that instance search
does not unfold the finitely supported functions. -/
def PD (s : ℕ) : Type := GenS s →₀ A1op

noncomputable instance (s : ℕ) : AddCommGroup (PD s) := inferInstanceAs (AddCommGroup (GenS s →₀ A1op))
noncomputable instance (s : ℕ) : Module A1op (PD s) := inferInstanceAs (Module A1op (GenS s →₀ A1op))
instance (s : ℕ) : Module.Free A1op (PD s) := inferInstanceAs (Module.Free A1op (GenS s →₀ A1op))

/-- `P s` is the degree-`s` piece of the total module. -/
noncomputable def toPD (s : ℕ) : Pdeg s ≃ₗ[A1op] PD s :=
  Finsupp.supportedEquivFinsupp {g : Gen | sdeg g = s}

/-- The inclusion of `P s` in the total module. -/
noncomputable def incl (s : ℕ) : PD s →ₗ[A1op] Pt :=
  (Pdeg s).subtype ∘ₗ (toPD s).symm.toLinearMap

theorem incl_mem {s : ℕ} (p : PD s) : incl s p ∈ Pdeg s := ((toPD s).symm p).2

theorem incl_injective (s : ℕ) : Function.Injective (incl s) :=
  Subtype.val_injective.comp (toPD s).symm.injective

theorem incl_toPD {s : ℕ} (p : Pt) (hp : p ∈ Pdeg s) : incl s (toPD s ⟨p, hp⟩) = p := by
  simp [incl]

/-- The differential `P (s + 1) → P s`. -/
noncomputable def delta (s : ℕ) : PD (s + 1) →ₗ[A1op] PD s :=
  (toPD s).toLinearMap ∘ₗ
    (d ∘ₗ incl (s + 1)).codRestrict (Pdeg s) fun p => d_mem_Pdeg (incl_mem p)

theorem incl_delta (s : ℕ) (p : PD (s + 1)) : incl s (delta s p) = d (incl (s + 1) p) := by
  simp [incl, delta]

theorem augRing_E (i : Idx) : augRing (E i) = if i = 0 then 1 else 0 := aug_e i

/-- The augmentation `P 0 → Mtw`. -/
noncomputable def epsLin : PD 0 →ₗ[A1op] Mtw := epsT ∘ₗ incl 0

theorem secGen_mem (m : ℕ) : secGen m ∈ Pdeg 0 := by
  rcases m with _ | m <;> exact single_mem_Pdeg rfl _

theorem sec_mem (m : Mtw) : sec m ∈ Pdeg 0 := by
  change Finsupp.linearCombination F2 secGen (m : ℕ →₀ F2) ∈ Pdeg 0
  exact Submodule.sum_mem _ fun i _ => F2_smul_mem_Pdeg _ (secGen_mem i)

theorem epsLin_surjective : Function.Surjective epsLin := by
  intro m
  refine ⟨toPD 0 ⟨sec m, sec_mem m⟩, ?_⟩
  exact (congrArg epsT (incl_toPD _ (sec_mem m))).trans (eps_sec m)

theorem range_delta_succ (s : ℕ) :
    LinearMap.range (delta (s + 1)) = LinearMap.ker (delta s) := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    apply LinearMap.mem_ker.2
    apply incl_injective
    rw [incl_delta, incl_delta, d_d, map_zero]
  · intro hp
    have hd : d (incl (s + 1) p) = 0 := by
      rw [← incl_delta, LinearMap.mem_ker.1 hp, map_zero]
    obtain ⟨q, hq, hdq⟩ := exact_succ s _ (incl_mem p) hd
    refine ⟨toPD (s + 2) ⟨q, hq⟩, ?_⟩
    apply incl_injective
    rw [incl_delta, incl_toPD, hdq]

theorem range_delta_zero : LinearMap.range (delta 0) = LinearMap.ker epsLin := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    apply LinearMap.mem_ker.2
    change epsT (incl 0 (delta 0 q)) = 0
    rw [incl_delta, epsT_d]
  · intro hp
    obtain ⟨q, hq, hdq⟩ := exact_zero _ (incl_mem p) (LinearMap.mem_ker.1 hp)
    refine ⟨toPD 1 ⟨q, hq⟩, ?_⟩
    apply incl_injective
    rw [incl_delta, incl_toPD, hdq]

instance (s : ℕ) : Projective (ModuleCat.of A1op (PD s)) := by
  infer_instance

/-! ## Minimality -/

theorem aug_single (g g' : Gen) (i : Idx) (hi : i ≠ 0) :
    augRing ((single g (E i) : Pt) g') = 0 := by
  rw [Finsupp.single_apply]
  split_ifs
  · rw [augRing_E, ite_eq_right hi]
  · exact map_zero _

theorem aug_add {x y : Pt} (hx : ∀ g, augRing (x g) = 0) (hy : ∀ g, augRing (y g) = 0) (g : Gen) :
    augRing ((x + y) g) = 0 := by
  rw [Finsupp.add_apply, map_add, hx, hy, add_zero]

theorem aug_dGen (g : Gen) : ∀ g', augRing (dGen g g') = 0 := by
  have h0 : ∀ g', augRing ((0 : Pt) g') = 0 := fun _ => map_zero _
  cases g with
  | tw l n => rcases l with _ | l <;> rcases n with _ | n <;> simp only [dGen] <;>
      (repeat' first | exact h0 | apply aug_add | exact fun _ => aug_single _ _ _ (by decide))
  | ev l n => rcases l with _ | l <;> simp only [dGen] <;>
      (repeat' first | exact h0 | apply aug_add | exact fun _ => aug_single _ _ _ (by decide))
  | od l n => rcases n with _ | n <;> simp only [dGen] <;>
      (repeat' first | exact h0 | apply aug_add | exact fun _ => aug_single _ _ _ (by decide))

/-- Every coefficient of a boundary lies in the augmentation ideal. -/
theorem aug_d (q : Pt) (g : Gen) : augRing (d q g) = 0 := by
  rw [d, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.coe_finsetSum,
    Finset.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun g' _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, map_mul, aug_dGen, mul_zero]

/-- A map from the total module to `F₂` vanishes on elements with all coefficients in the
augmentation ideal. -/
theorem total_hom_kills (ψ : Pt →ₗ[A1op] F2) (p : Pt) (hp : ∀ g, augRing (p g) = 0) :
    ψ p = 0 := by
  conv_lhs => rw [← Finsupp.sum_single p]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun g _ => ?_
  have hs : (single g (p g) : Pt) = p g • single g 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul]
  change augRing (p g) * ψ (single g 1) = 0
  rw [hp g, zero_mul]

/-- **Minimality.** A map `P s → F₂` kills the image of the differential. -/
theorem hom_kills_range_delta (s : ℕ) (φ : PD s →ₗ[A1op] F2) (p : PD s)
    (hp : p ∈ LinearMap.range (delta s)) : φ p = 0 := by
  obtain ⟨q, rfl⟩ := hp
  classical
  let ψ : Pt →ₗ[A1op] F2 :=
    φ ∘ₗ (toPD (s)).toLinearMap ∘ₗ Finsupp.restrictDom A1op A1op {g | sdeg g = s}
  have hψ : ψ (d (incl (s + 1) q)) = φ (delta (s) q) := by
    change φ (toPD (s) (Finsupp.restrictDom A1op A1op {g | sdeg g = s}
      (d (incl (s + 1) q)))) = _
    congr 1
    apply incl_injective
    rw [incl_delta]
    have hmem : d (incl (s + 1) q) ∈ Pdeg (s) := d_mem_Pdeg (incl_mem q)
    have hr : Finsupp.restrictDom A1op A1op {g | sdeg g = s} (d (incl (s + 1) q))
        = ⟨d (incl (s + 1) q), hmem⟩ := by
      apply Subtype.ext
      rw [Finsupp.restrictDom_apply]
      exact (Finsupp.filter_eq_self_iff _ _).2 fun g hg => by
        by_contra hne
        exact hg ((Finsupp.mem_supported' A1op _).1 hmem g hne)
    rw [hr]
    exact incl_toPD _ hmem
  rw [← hψ]
  exact total_hom_kills ψ _ (aug_d _)

/-- A map `P (s + 1) → F₂` kills the kernel of the differential. -/
theorem hom_kills_ker_delta (s : ℕ) (φ : PD (s + 1) →ₗ[A1op] F2) (p : PD (s + 1))
    (hp : p ∈ LinearMap.ker (delta s)) : φ p = 0 := by
  rw [← range_delta_succ] at hp
  exact hom_kills_range_delta (s + 1) φ p hp

/-- A map `P 0 → F₂` kills the kernel of the augmentation. -/
theorem hom_kills_ker_epsLin (φ : PD 0 →ₗ[A1op] F2) (p : PD 0) (hp : p ∈ LinearMap.ker epsLin) :
    φ p = 0 := by
  rw [← range_delta_zero] at hp
  exact hom_kills_range_delta 0 φ p hp

/-- Maps from the free module `P s` to `F₂` are the functions on the generators. -/
noncomputable def homPDEquiv (s : ℕ) : (PD s →ₗ[A1op] F2) ≃ₗ[F2] (GenS s → F2) where
  toFun φ g := φ (single g 1 : GenS s →₀ A1op)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := (Finsupp.linearCombination A1op f : (GenS s →₀ A1op) →ₗ[A1op] F2)
  left_inv φ := by
    refine Finsupp.lhom_ext' (M := A1op) (N := F2) fun g => LinearMap.ext_ring ?_
    change Finsupp.linearCombination A1op _ (single g 1) = φ (single g 1 : GenS s →₀ A1op)
    rw [Finsupp.linearCombination_single, one_smul]
  right_inv f := by
    funext g
    change Finsupp.linearCombination A1op f (single g 1) = f g
    rw [Finsupp.linearCombination_single, one_smul]

/-! ## Dimension shifting along the resolution -/

/-- Dimension shifting along `ker ε → P 0 → Mtw`. -/
noncomputable def epsShift (n : ℕ) :
    Ext (ModuleCat.of A1op (LinearMap.ker epsLin)) trivialModule (n + 1) ≃ₗ[F2]
      Ext twistedModule trivialModule (n + 2) := by
  letI : Projective (kernelSequence epsLin).X₂ :=
    (inferInstance : Projective (ModuleCat.of A1op (PD 0)))
  exact extShift (kernelSequence_shortExact epsLin epsLin_surjective) trivialModule n

/-- Equal degrees have the same generators. -/
def genSCongr {s t : ℕ} (h : s = t) : GenS s ≃ GenS t :=
  Equiv.subtypeEquivRight fun _ => by simp [h]

/-- `Ext¹(ker d, F₂)` for the `i`-th differential. -/
noncomputable def extKerDeltaOne (i : ℕ) :
    Ext (ModuleCat.of A1op (LinearMap.ker (delta i))) trivialModule 1 ≃ₗ[F2] (GenS (i + 3) → F2) :=
  (extFirstOfProjective (delta (i + 1)) (delta i) (range_delta_succ i)
    (hom_kills_ker_delta (i + 1))).symm.trans (ModuleCat.homLinearEquiv.trans
      ((homSyzygyEquiv (delta (i + 2)) (delta (i + 1)) (range_delta_succ (i + 1))
        (hom_kills_ker_delta (i + 2))).trans (homPDEquiv (i + 3))))

/-- `Extʲ⁺¹(ker d, F₂)` for the `i`-th differential. -/
noncomputable def extKerDelta : ∀ j i : ℕ,
    Ext (ModuleCat.of A1op (LinearMap.ker (delta i))) trivialModule (j + 1) ≃ₗ[F2]
      (GenS (i + j + 3) → F2)
  | 0, i => extKerDeltaOne i
  | j + 1, i => (shiftOfProjective (delta (i + 1)) (delta i) (range_delta_succ i) j).symm.trans
      ((extKerDelta j (i + 1)).trans (LinearEquiv.funCongrLeft F2 F2
        (genSCongr (by omega))))

/-- `Ext¹(Mtw, F₂) ≅ Hom(ker ε, F₂)`. -/
noncomputable def epsFirst :
    (ModuleCat.of A1op (LinearMap.ker epsLin) ⟶ trivialModule) ≃ₗ[F2]
      Ext twistedModule trivialModule 1 := by
  letI : Projective (kernelSequence epsLin).X₂ :=
    (inferInstance : Projective (ModuleCat.of A1op (PD 0)))
  apply extFirst (kernelSequence_shortExact epsLin epsLin_surjective) trivialModule
  intro φ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (x : LinearMap.ker epsLin)
  exact hom_kills_ker_epsLin φ.hom x.1 x.2

/-- **`Extˢ(Mtw, F₂)` over `A(1)` (as `A1op`), in every degree.** Mathlib's derived `Ext` of the
Spin-`ℤ₄` module into the trivial module is the space of functions to `F₂` on the generators of
homological degree `s`. -/
noncomputable def derivedExtEquiv : ∀ s : ℕ,
    Ext twistedModule trivialModule s ≃ₗ[F2] (GenS s → F2)
  | 0 => by
    have e₁ : (twistedModule ⟶ trivialModule) ≃ₗ[F2] (Mtw →ₗ[A1op] F2) := ModuleCat.homLinearEquiv
    exact (Ext.linearEquiv₀ (R := F2)).trans (e₁.trans
      ((precompEquiv epsLin epsLin_surjective fun φ z x hzx =>
        eq_of_sub_mem_of_kills (LinearMap.ker epsLin) φ (hom_kills_ker_epsLin φ)
          (by rw [LinearMap.mem_ker, map_sub, hzx, sub_self])).trans (homPDEquiv 0)))
  | 1 => epsFirst.symm.trans (ModuleCat.homLinearEquiv.trans
      ((homSyzygyEquiv (delta 0) epsLin range_delta_zero (hom_kills_ker_delta 0)).trans
        (homPDEquiv 1)))
  | 2 => (epsShift 0).symm.trans
      ((extFirstOfProjective (delta 0) epsLin range_delta_zero (hom_kills_ker_delta 0)).symm.trans
        (ModuleCat.homLinearEquiv.trans
          ((homSyzygyEquiv (delta 1) (delta 0) (range_delta_succ 0)
            (hom_kills_ker_delta 1)).trans (homPDEquiv 2))))
  | m + 3 => (epsShift (m + 1)).symm.trans
      ((shiftOfProjective (delta 0) epsLin range_delta_zero m).symm.trans
        ((extKerDelta m 0).trans (LinearEquiv.funCongrLeft F2 F2
          (genSCongr (by omega)))))

/-! ## Stems -/

/-- The stem of a generator: internal degree minus homological degree. -/
def stem (g : Gen) : ℕ := tdeg g - sdeg g

theorem sdeg_add_stem (g : Gen) : sdeg g + stem g = tdeg g := by
  cases g <;> simp only [stem, sdeg, tdeg] <;> omega

theorem stem_tw (l n : ℕ) : stem (tw l n) = 4 * l := by simp only [stem, sdeg, tdeg]; omega
theorem stem_ev (l n : ℕ) : stem (ev l n) = 4 * (l + n) + 1 := by
  simp only [stem, sdeg, tdeg]; omega
theorem stem_od (l n : ℕ) : stem (od l n) = 4 * (l + n) + 1 := by
  simp only [stem, sdeg, tdeg]; omega

/-- **Every generator lies in a stem congruent to `0` or `1` modulo `4`.** -/
theorem stem_mod_four (g : Gen) : stem g % 4 = 0 ∨ stem g % 4 = 1 := by
  cases g <;> simp only [stem_tw, stem_ev, stem_od] <;> omega

/-- **There is no generator in stem `6`**, in any homological degree. -/
theorem no_stem_six (g : Gen) : stem g ≠ 6 := by
  have := stem_mod_four g; omega

/-- The generators in stem `5`. -/
theorem stem_five_iff (g : Gen) :
    stem g = 5 ↔ g = ev 0 1 ∨ g = od 0 1 ∨ g = ev 1 0 ∨ g = od 1 0 := by
  cases g <;> simp [stem_tw, stem_ev, stem_od] <;> omega

/-- **Stem `5` has exactly one generator in each homological degree `0, 1, 2, 3`.** -/
theorem existsUnique_stem_five (s : ℕ) (hs : s ≤ 3) : ∃! g : Gen, sdeg g = s ∧ stem g = 5 := by
  have h : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · refine ⟨ev 0 1, ⟨rfl, rfl⟩, ?_⟩
    rintro g ⟨h1, h2⟩
    rcases (stem_five_iff g).1 h2 with rfl | rfl | rfl | rfl <;> simp [sdeg] at h1 ⊢
  · refine ⟨od 0 1, ⟨rfl, rfl⟩, ?_⟩
    rintro g ⟨h1, h2⟩
    rcases (stem_five_iff g).1 h2 with rfl | rfl | rfl | rfl <;> simp [sdeg] at h1 ⊢
  · refine ⟨ev 1 0, ⟨rfl, rfl⟩, ?_⟩
    rintro g ⟨h1, h2⟩
    rcases (stem_five_iff g).1 h2 with rfl | rfl | rfl | rfl <;> simp [sdeg] at h1 ⊢
  · refine ⟨od 1 0, ⟨rfl, rfl⟩, ?_⟩
    rintro g ⟨h1, h2⟩
    rcases (stem_five_iff g).1 h2 with rfl | rfl | rfl | rfl <;> simp [sdeg] at h1 ⊢

/-- **Stem `5` has no generator in homological degree `4` or higher.** -/
theorem no_stem_five_of_four_le (g : Gen) (hg : 4 ≤ sdeg g) : stem g ≠ 5 := by
  intro h
  rcases (stem_five_iff g).1 h with rfl | rfl | rfl | rfl <;> simp [sdeg] at hg

/-- **The `h₀` tower in stem `5`.** The differential of each stem-5 generator of homological degree
`1, 2, 3` has coefficient `Sq¹` at the stem-5 generator one degree below. -/
theorem stem_five_h0_tower :
    dGen (od 0 1) (ev 0 1) = E 1 ∧ dGen (ev 1 0) (od 0 1) = E 1 ∧ dGen (od 1 0) (ev 1 0) = E 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [dGen]

/-- The generators in stem `4`: one in each homological degree `≥ 2`. -/
theorem stem_four_iff (g : Gen) : stem g = 4 ↔ ∃ n, g = tw 1 n ∧ sdeg g = n + 2 := by
  cases g with
  | tw l n =>
    simp only [stem_tw, tw.injEq, sdeg]
    constructor
    · intro h; exact ⟨n, ⟨by omega, rfl⟩, by omega⟩
    · rintro ⟨m, ⟨rfl, _⟩, _⟩; rfl
  | ev l n => simp [stem_ev]; omega
  | od l n => simp [stem_od]; omega

/-- **The infinite `h₀` tower in stem `4`.** Each differential has coefficient `Sq¹` at the stem-4
generator one degree below. -/
theorem stem_four_h0_tower (n : ℕ) : dGen (tw 1 (n + 1)) (tw 1 n) = E 1 := by
  simp [dGen]

/-! ## Graded cochains and their dimension in each stem -/

/-- The maps `P s → F₂` of internal degree `t`: those that vanish on every element of internal degree
other than `t`. Because the resolution is minimal the coboundary is zero (`coboundary_eq_zero`), so
this is the group of bidegree `(s, t)` in the cohomology of the graded `Hom` complex. -/
def gradedHom (s t : ℕ) : Submodule F2 (PD s →ₗ[A1op] F2) where
  carrier := {φ | ∀ t', t' ≠ t → ∀ x : PD s, incl s x ∈ Hdeg t' → φ x = 0}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := fun {φ ψ} hφ hψ t' ht x hx => by
    rw [LinearMap.add_apply, hφ t' ht x hx, hψ t' ht x hx, add_zero]
  smul_mem' := fun c φ hφ t' ht x hx => by
    rw [LinearMap.smul_apply, hφ t' ht x hx, smul_zero]

/-- **The coboundary vanishes**: `φ ∘ d = 0` for every `φ : P s → F₂`. -/
theorem coboundary_eq_zero (s : ℕ) (φ : PD s →ₗ[A1op] F2) : φ ∘ₗ delta s = 0 :=
  LinearMap.ext fun x => hom_kills_range_delta s φ _ (LinearMap.mem_range_self _ x)

/-- The generator `g` as an element of `P s`. -/
noncomputable def genPD {s : ℕ} (g : GenS s) : PD s := (single g 1 : GenS s →₀ A1op)

theorem incl_genPD {s : ℕ} (g : GenS s) : incl s (genPD g) = single g.1 1 := by
  have h : genPD g = toPD s ⟨single g.1 1, single_mem_Pdeg g.2 1⟩ := by
    refine Finsupp.ext fun g' => ?_
    change (single g 1 : GenS s →₀ A1op) g' = (single g.1 1 : Pt) g'.1
    rw [Finsupp.single_apply, Finsupp.single_apply]
    simp only [Subtype.ext_iff]
  rw [h, incl_toPD]

/-- A map of internal degree `t` vanishes on the generators of other internal degrees, and this
characterizes such maps. -/
theorem mem_gradedHom_iff (s t : ℕ) (φ : PD s →ₗ[A1op] F2) :
    φ ∈ gradedHom s t ↔ ∀ g : GenS s, tdeg g.1 ≠ t → homPDEquiv s φ g = 0 := by
  constructor
  · intro h g hg
    refine h (tdeg g.1) hg (genPD g) ?_
    rw [incl_genPD, ← E_zero_eq_one]
    exact single_mem_Hdeg (by simp [ideg])
  · intro h t' ht x hx
    classical
    let ψ : Pt →ₗ[A1op] F2 :=
      φ ∘ₗ (toPD s).toLinearMap ∘ₗ Finsupp.restrictDom A1op A1op {g | sdeg g = s}
    have hψ : ∀ y : PD s, ψ (incl s y) = φ y := by
      intro y
      change φ (toPD s (Finsupp.restrictDom A1op A1op {g | sdeg g = s} (incl s y))) = φ y
      congr 1
      apply incl_injective
      have hr : Finsupp.restrictDom A1op A1op {g | sdeg g = s} (incl s y)
          = ⟨incl s y, incl_mem y⟩ := by
        apply Subtype.ext
        rw [Finsupp.restrictDom_apply]
        exact (Finsupp.filter_eq_self_iff _ _).2 fun g hg => by
          by_contra hne
          exact hg ((Finsupp.mem_supported' A1op _).1 (incl_mem y) g hne)
      rw [hr]
      exact incl_toPD _ (incl_mem y)
    have hgen : ∀ g : Gen, tdeg g ≠ t → ψ (single g 1) = 0 := by
      intro g hg
      by_cases hs : sdeg g = s
      · have := h ⟨g, hs⟩ hg
        rw [← incl_genPD ⟨g, hs⟩, hψ]
        exact this
      · have h0 : Finsupp.restrictDom A1op A1op {g | sdeg g = s} (single g (1 : A1op)) = 0 := by
          apply Subtype.ext
          rw [Finsupp.restrictDom_apply]
          exact Finsupp.filter_single_of_neg _ hs
        change φ (toPD s (Finsupp.restrictDom A1op A1op {g | sdeg g = s} (single g 1))) = 0
        exact (congrArg (fun p => φ (toPD s p)) h0).trans
          ((congrArg φ (toPD s).toLinearMap.map_zero).trans (map_zero φ))
    rw [← hψ]
    generalize incl s x = p at hx
    induction hx using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨g, i, hi, rfl⟩ := hp
      have hs : (single g (E i) : Pt) = E i • single g 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_smul]
      change augRing (E i) * ψ (single g 1) = 0
      rw [augRing_E]
      split_ifs with h0
      · subst h0
        rw [hgen g (by simp [ideg] at hi; omega), mul_zero]
      · rw [zero_mul]
    | zero => exact map_zero ψ
    | add p q _ _ hp hq => rw [map_add, hp, hq, add_zero]
    | smul c p _ hp =>
      have hc : c = 0 ∨ c = 1 := by revert c; decide
      rcases hc with rfl | rfl
      · rw [zero_smul, map_zero]
      · rw [one_smul, hp]

/-- The generators of homological degree `s` and internal degree `t`. -/
abbrev GenST (s t : ℕ) : Type := {g : GenS s // tdeg g.1 = t}

/-- Maps of internal degree `t` are the functions on the generators of internal degree `t`. -/
noncomputable def gradedHomEquiv (s t : ℕ) : gradedHom s t ≃ₗ[F2] (GenST s t → F2) := by
  classical
  refine LinearEquiv.ofBijective
    ((LinearMap.funLeft F2 F2 (Subtype.val : GenST s t → GenS s)) ∘ₗ
      (homPDEquiv s).toLinearMap ∘ₗ (gradedHom s t).subtype) ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun φ hφ => ?_
    apply Subtype.ext
    apply (homPDEquiv s).injective
    funext g
    rw [ZeroMemClass.coe_zero, map_zero]
    by_cases hg : tdeg g.1 = t
    · exact congrFun hφ ⟨g, hg⟩
    · exact (mem_gradedHom_iff s t φ.1).1 φ.2 g hg
  · intro f
    let f' : GenS s → F2 := fun g => if h : tdeg g.1 = t then f ⟨g, h⟩ else 0
    refine ⟨⟨(homPDEquiv s).symm f', (mem_gradedHom_iff s t _).2 fun g hg => ?_⟩, ?_⟩
    · rw [LinearEquiv.apply_symm_apply]; exact dite_eq_right hg
    · funext g
      change homPDEquiv s ((homPDEquiv s).symm f') g.1 = f g
      rw [LinearEquiv.apply_symm_apply]; exact dite_eq_left g.2

theorem finrank_gradedHom_one (s t : ℕ) (g : Gen)
    (h : ∀ g', sdeg g' = s ∧ tdeg g' = t ↔ g' = g) :
    Module.finrank F2 (gradedHom s t) = 1 := by
  have : Unique (GenST s t) :=
    { default := ⟨⟨g, ((h g).2 rfl).1⟩, ((h g).2 rfl).2⟩
      uniq := fun x => Subtype.ext (Subtype.ext ((h _).1 ⟨x.1.2, x.2⟩)) }
  rw [(gradedHomEquiv s t).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_unique]

theorem finrank_gradedHom_zero (s t : ℕ) (h : ∀ g, ¬ (sdeg g = s ∧ tdeg g = t)) :
    Module.finrank F2 (gradedHom s t) = 0 := by
  have : IsEmpty (GenST s t) := ⟨fun x => h _ ⟨x.1.2, x.2⟩⟩
  let _ : Fintype (GenST s t) := Fintype.ofIsEmpty
  rw [(gradedHomEquiv s t).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_eq_zero]

/-- **Stem `5`.** The cohomology of the graded `Hom` complex in stem `5` has dimension `1` in
homological degrees `0, 1, 2, 3` and `0` above. -/
theorem finrank_stem_five (s : ℕ) :
    Module.finrank F2 (gradedHom s (s + 5)) = if s ≤ 3 then 1 else 0 := by
  split_ifs with hs
  · obtain ⟨g, ⟨h1, h2⟩, hu⟩ := existsUnique_stem_five s hs
    refine finrank_gradedHom_one s _ g fun g' => ⟨fun h => hu g' ⟨h.1, ?_⟩, ?_⟩
    · have := sdeg_add_stem g'; omega
    · rintro rfl; have := sdeg_add_stem g'; omega
  · refine finrank_gradedHom_zero s _ fun g h => no_stem_five_of_four_le g (by omega) ?_
    have := sdeg_add_stem g; omega

/-- **Stem `6` is zero** in every homological degree. -/
theorem finrank_stem_six (s : ℕ) : Module.finrank F2 (gradedHom s (s + 6)) = 0 :=
  finrank_gradedHom_zero s _ fun g h => no_stem_six g (by have := sdeg_add_stem g; omega)

/-- Stem `6` is the zero space, not an infinite-dimensional one. -/
theorem subsingleton_stem_six (s : ℕ) : Subsingleton (gradedHom s (s + 6)) := by
  have : IsEmpty (GenST s (s + 6)) := ⟨fun x => no_stem_six x.1.1 (by
    have h := sdeg_add_stem x.1.1
    have h1 : sdeg x.1.1 = s := x.1.2
    have h2 := x.2
    omega)⟩
  exact (gradedHomEquiv s (s + 6)).injective.subsingleton

/-- **Stem `4`** has dimension `1` in every homological degree `≥ 2` and `0` below. -/
theorem finrank_stem_four (s : ℕ) :
    Module.finrank F2 (gradedHom s (s + 4)) = if 2 ≤ s then 1 else 0 := by
  split_ifs with hs
  · obtain ⟨n, rfl⟩ : ∃ n, s = n + 2 := ⟨s - 2, by omega⟩
    refine finrank_gradedHom_one _ _ (tw 1 n) fun g => ⟨fun h => ?_, ?_⟩
    · obtain ⟨m, rfl, hm⟩ := (stem_four_iff g).1 (by have := sdeg_add_stem g; omega)
      rw [show m = n by omega]
    · rintro rfl; simp only [sdeg, tdeg]; omega
  · refine finrank_gradedHom_zero s _ fun g h => ?_
    obtain ⟨m, _, hm⟩ := (stem_four_iff g).1 (by have := sdeg_add_stem g; omega)
    omega

/-- The internal degree of the generators of the resolution of `F₂` in `A1PeriodicResolution`. -/
def tdegTrivial : Periodic.Gen → ℕ
  | (k, .x n) => 12 * k + n
  | (k, .y) => 12 * k + 2
  | (k, .z) => 12 * k + 4
  | (k, .w n) => 12 * k + n + 7

/-- `tdegTrivial` is the internal degree: the differential of `A1PeriodicResolution` is homogeneous
for it. -/
theorem dGen_trivial_homogeneous (g : Periodic.Gen) :
    Periodic.dGen g ∈ Submodule.span F2
      {x : Periodic.Pt | ∃ g' i, tdegTrivial g' + ideg i = tdegTrivial g ∧ x = single g' (E i)} := by
  have hs : ∀ (g' : Periodic.Gen) (i : Idx), tdegTrivial g' + ideg i = tdegTrivial g →
      (single g' (E i) : Periodic.Pt) ∈ Submodule.span F2
        {x : Periodic.Pt | ∃ g' i, tdegTrivial g' + ideg i = tdegTrivial g ∧ x = single g' (E i)} :=
    fun g' i h => Submodule.subset_span ⟨g', i, h, rfl⟩
  obtain ⟨k, t⟩ := g
  rcases k with _ | k <;> cases t with
  | x n =>
    rcases n with _ | n <;> simp only [Periodic.dGen, Periodic.corr] <;>
      (repeat' first
        | exact zero_mem _
        | apply add_mem
        | (apply hs; simp [tdegTrivial, ideg]; try omega))
  | w n =>
    rcases n with _ | n <;> simp only [Periodic.dGen] <;>
      (repeat' first
        | apply add_mem
        | (apply hs; simp [tdegTrivial, ideg]; try omega))
  | _ =>
    simp only [Periodic.dGen]
    repeat' first
      | apply add_mem
      | (apply hs; simp [tdegTrivial, ideg]; try omega)

/-- **The resolution of `F₂` has no generator in stem 5**, in any homological degree. -/
theorem no_stem_five_trivial (g : Periodic.Gen) : tdegTrivial g ≠ Periodic.sdeg g + 5 := by
  obtain ⟨k, t⟩ := g
  cases t <;> simp only [tdegTrivial, Periodic.sdeg] <;> omega

end SKEFTHawking.A1.SpinZ4
