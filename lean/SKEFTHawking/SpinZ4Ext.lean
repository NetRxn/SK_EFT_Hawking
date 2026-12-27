import SKEFTHawking.A1ExtAllDegrees
import SKEFTHawking.SpinZ4Resolution

/-!
# Derived `Ext` of the Spin-`ℤ₄` module over `A(1)`

For the module `Mtw` of `SpinZ4Homotopy` (degrees `0` to `6` of `F₂[a]·U` with
`Sq²U = a²U`), Mathlib's derived `Ext n` into the trivial module `F₂` has `F₂`-dimension
`genRank n = extRank n + 2`, that is `3, 4, 4, 4, 5, 6, 6, 6, …`
(`derived_ext_finrank`).

## Stem 5

The generators of the minimal resolution (minimality: `hom_kills_range_delta`) carry an internal
degree that the differential preserves (`d_mem_Hdeg`). `card_stem_five`: among the generators of homological degree `s`, the number with
internal degree `s + 5` is `1` for `s ≤ 3` and `0` for every `s ≥ 4`.
`stem_five_h0_tower`: consecutive ones are joined by a coefficient `Sq¹` in the differential, which
is the way multiplication by `h₀` appears in a minimal resolution. For comparison,
`no_stem_five_trivial`: the resolution of `F₂` itself in `A1PeriodicResolution` has no generator
in stem `5` in any homological degree.

## Scope

* The algebra is `A1op`. In the basis `E` its product is the standard Milnor product
  (`E 1 * E 2 = E 3`, that is `Sq¹Sq² = Sq³`), so left `A1op`-modules are left `A(1)`-modules in the
  usual convention. The name comes from `A1sub`, whose matrix product is the reverse one.
* The truncation changes stem `6`: the generator `(0, r1)` lies there, and the full module
  `F₂[a]·U` has no class in stem `6` in the range computed outside Lean (`s ≤ 9`). The absence of
  Adams differentials into stem `5` must therefore be argued for `F₂[a]·U`, not for `Mtw`.
* The derived `Ext` groups are ungraded: `derived_ext_finrank` is the total dimension in each
  homological degree, and the stem count is a statement about the generators of the resolution.
* No Yoneda product is defined; the `h₀` tower is the statement about coefficients of `d`.
* No topology is formalized. In the literature the four classes in stem `5` give a group of order
  `16`, cyclic by the `h₀` extensions. Campbell (arXiv:1708.04264, §7.8, Theorem 7.9) obtains
  `ℤ₁₆` in degree `5` by this route; Tachikawa and Yonekura (arXiv:1805.02772, §3.4) obtain it by
  the Smith homomorphism and an Atiyah–Hirzebruch bound. That conclusion is cited, not proved.
-/

namespace SKEFTHawking.A1.SpinZ4

open CategoryTheory CategoryTheory.Abelian SKEFTHawking.A1 SKEFTHawking.A1.Derived Finsupp Typ
open SKEFTHawking.A1.Periodic (E coordA coordA_E extRank extFirstOfProjective shiftOfProjective)

-- One membership tactic runs over many generator patterns, and `omega` is unused in some.
set_option linter.unusedTactic false

attribute [local instance] Derived.instHasExtModuleCatA1op Derived.instModuleA1opF2
  Derived.instSMulCommClassA1opF2

/-- `Mtw` as an object of the module category. -/
noncomputable abbrev twistedModule : ModuleCat.{0} A1op := ModuleCat.of A1op Mtw

/-! ## Counting generators -/

/-- The family members at homological degree `r` inside one period. -/
def fiber : ℕ → Finset Typ
  | 0 => {a 0, p0, q0}
  | 1 => {a 1, p1, q1, r1}
  | 2 => {a 2, c 0, q2, r2}
  | 3 => {a 3, c 1, q3, r3}
  | r + 4 => {a (r + 4), c (r + 2)}

theorem mem_fiber (r k : ℕ) (t : Typ) : t ∈ fiber r ↔ sdeg (k, t) = 4 * k + r := by
  rcases r with _ | _ | _ | _ | r <;> cases t <;> simp [fiber, sdeg] <;> omega

/-- The generators of degree `s`, as a finite set. -/
def gensF (s : ℕ) : Finset Gen :=
  (Finset.range (s / 4 + 1)).sigma (fun k => fiber (s - 4 * k)) |>.map
    (Equiv.sigmaEquivProd ℕ Typ).toEmbedding

theorem mem_gensF (s : ℕ) (g : Gen) : g ∈ gensF s ↔ sdeg g = s := by
  obtain ⟨k, t⟩ := g
  have hk : 4 * k ≤ sdeg (k, t) := by cases t <;> simp only [sdeg] <;> omega
  have hm : (k, t) ∈ gensF s ↔ k < s / 4 + 1 ∧ t ∈ fiber (s - 4 * k) := by
    simp [gensF]
  rw [hm, mem_fiber _ k]
  omega

/-- The number of generators in homological degree `n`, and the dimension of `Extⁿ`. -/
def genRank (n : ℕ) : ℕ := extRank n + 2

theorem card_fiber (r : ℕ) :
    (fiber r).card = if r = 0 then 3 else if r < 4 then 4 else 2 := by
  rcases r with _ | _ | _ | _ | r <;> simp [fiber]

theorem card_gensF_aux (q : ℕ) : ∀ r < 4, (gensF (4 * q + r)).card = genRank (4 * q + r) := by
  have hc : ∀ s, (gensF s).card = ∑ k ∈ Finset.range (s / 4 + 1), (fiber (s - 4 * k)).card := by
    intro s; rw [gensF, Finset.card_map, Finset.card_sigma]
  intro r hr
  have hq : (4 * q + r) / 4 = q := by omega
  rw [hc, hq, Finset.sum_range_succ]
  have h2 : ∑ k ∈ Finset.range q, (fiber (4 * q + r - 4 * k)).card = ∑ _k ∈ Finset.range q, 2 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.1 hk
    rw [card_fiber, ite_eq_right (by omega), ite_eq_right (by omega)]
  have h1 : 4 * q + r - 4 * q = r := by omega
  rw [h2, h1, card_fiber, Finset.sum_const, Finset.card_range, genRank, extRank, hq]
  have hm : (4 * q + r) % 4 = r := by omega
  rw [hm, smul_eq_mul]
  split_ifs <;> omega

theorem card_gensF (s : ℕ) : (gensF s).card = genRank s := by
  have h := card_gensF_aux (s / 4) (s % 4) (by omega)
  rwa [show 4 * (s / 4) + s % 4 = s by omega] at h

/-! ## The resolution as module maps between the degree pieces -/

noncomputable instance (s : ℕ) : Fintype ↥{g : Gen | sdeg g = s} :=
  Fintype.ofFinset (gensF s) (mem_gensF s)

theorem card_GenS (s : ℕ) : Fintype.card ↥{g : Gen | sdeg g = s} = genRank s := by
  rw [Fintype.card_ofFinset, card_gensF]

/-- The generators of homological degree `s`. -/
abbrev GenS (s : ℕ) : Type := ↥{g : Gen | sdeg g = s}

/-- The free module `P s` on the generators of degree `s`. -/
abbrev PD (s : ℕ) : Type := GenS s → A1op

/-- `P s` is the degree-`s` piece of the total module. -/
noncomputable def toPD (s : ℕ) : Pdeg s ≃ₗ[A1op] PD s :=
  (Finsupp.supportedEquivFinsupp {g : Gen | sdeg g = s}).trans
    (Finsupp.linearEquivFunOnFinite A1op A1op (GenS s))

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

theorem secGen_mem (i : Fin 7) : secGen i ∈ Pdeg 0 := by
  fin_cases i <;> exact single_mem_Pdeg rfl _

theorem sec_mem (m : Mtw) : sec m ∈ Pdeg 0 := by
  rw [sec_apply]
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
  obtain ⟨k, t⟩ := g
  rcases k with _ | k <;> cases t with
  | a n =>
    rcases n with _ | n <;> simp only [dGen, corr] <;>
      (repeat' first
        | exact h0
        | apply aug_add
        | exact fun _ => aug_single _ _ _ (by decide))
  | c n =>
    rcases n with _ | n <;> simp only [dGen] <;>
      (repeat' first
        | apply aug_add
        | exact fun _ => aug_single _ _ _ (by decide))
  | _ =>
    simp only [dGen]
    repeat' first
      | exact h0
      | apply aug_add
      | exact fun _ => aug_single _ _ _ (by decide)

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

/-- Maps from the free module `P s` to `F₂` form a space of dimension the number of generators. -/
theorem finrank_hom_PD (s : ℕ) : Module.finrank F2 (PD s →ₗ[A1op] F2) = genRank s := by
  let c := LinearEquiv.funCongrLeft A1op A1op (Fintype.equivFin (GenS s))
  let e : (PD s →ₗ[A1op] F2) ≃ₗ[F2] ((Fin (Fintype.card (GenS s)) → A1op) →ₗ[A1op] F2) :=
    precompEquiv c.toLinearMap c.surjective (fun f z x hzx => by
      have hzx' : z = x := c.injective hzx
      rw [hzx'])
  rw [e.finrank_eq, finrank_hom_free, card_GenS]

/-! ## Dimension shifting along the resolution -/

/-- Dimension shifting along `ker ε → P 0 → Mtw`. -/
noncomputable def epsShift (n : ℕ) :
    Ext (ModuleCat.of A1op (LinearMap.ker epsLin)) trivialModule (n + 1) ≃ₗ[F2]
      Ext twistedModule trivialModule (n + 2) := by
  letI : Projective (kernelSequence epsLin).X₂ :=
    (inferInstance : Projective (ModuleCat.of A1op (PD 0)))
  exact extShift (kernelSequence_shortExact epsLin epsLin_surjective) trivialModule n

theorem finrank_ext_ker_delta_one (i : ℕ) :
    Module.finrank F2 (Ext (ModuleCat.of A1op (LinearMap.ker (delta i))) trivialModule 1)
      = genRank (i + 3) := by
  let e := (extFirstOfProjective (delta (i + 1)) (delta i) (range_delta_succ i)
    (hom_kills_ker_delta (i + 1))).symm.trans (ModuleCat.homLinearEquiv.trans
      (homSyzygyEquiv (delta (i + 2)) (delta (i + 1)) (range_delta_succ (i + 1))
        (hom_kills_ker_delta (i + 2))))
  exact e.finrank_eq.trans (finrank_hom_PD (i + 3))

theorem finrank_ext_ker_delta (j : ℕ) : ∀ i m : ℕ, m = i + j + 3 →
    Module.finrank F2 (Ext (ModuleCat.of A1op (LinearMap.ker (delta i))) trivialModule (j + 1))
      = genRank m := by
  induction j with
  | zero =>
    intro i m hm
    subst hm
    exact finrank_ext_ker_delta_one i
  | succ j ih =>
    intro i m hm
    rw [← (shiftOfProjective (delta (i + 1)) (delta i) (range_delta_succ i) j).finrank_eq]
    exact ih (i + 1) m (by omega)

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

/-- **The dimension of `Extⁿ(Mtw, F₂)` over `A(1)` (as `A1op`), in every degree.** Mathlib's
derived `Ext` of the Spin-`ℤ₄` module into the trivial module has `F₂`-dimension `genRank n`:
`3, 4, 4, 4` and two more every four degrees. Ungraded: this is the total dimension in homological
degree `n`. -/
theorem derived_ext_finrank (n : ℕ) :
    Module.finrank F2 (Ext twistedModule trivialModule n) = genRank n := by
  rcases n with _ | _ | _ | m
  · have e₁ : (twistedModule ⟶ trivialModule) ≃ₗ[F2] (Mtw →ₗ[A1op] F2) := ModuleCat.homLinearEquiv
    let e : Ext twistedModule trivialModule 0 ≃ₗ[F2] (PD 0 →ₗ[A1op] F2) :=
      (Ext.linearEquiv₀ (R := F2)).trans (e₁.trans
        (precompEquiv epsLin epsLin_surjective fun φ z x hzx =>
          eq_of_sub_mem_of_kills (LinearMap.ker epsLin) φ (hom_kills_ker_epsLin φ)
            (by rw [LinearMap.mem_ker, map_sub, hzx, sub_self])))
    exact e.finrank_eq.trans (finrank_hom_PD 0)
  · let e := epsFirst.symm.trans (ModuleCat.homLinearEquiv.trans
      (homSyzygyEquiv (delta 0) epsLin range_delta_zero (hom_kills_ker_delta 0)))
    exact e.finrank_eq.trans (finrank_hom_PD 1)
  · let e := (epsShift 0).symm.trans
      ((extFirstOfProjective (delta 0) epsLin range_delta_zero (hom_kills_ker_delta 0)).symm.trans
        (ModuleCat.homLinearEquiv.trans
          (homSyzygyEquiv (delta 1) (delta 0) (range_delta_succ 0) (hom_kills_ker_delta 1))))
    exact e.finrank_eq.trans (finrank_hom_PD 2)
  · rw [← (epsShift (m + 1)).finrank_eq,
      ← (shiftOfProjective (delta 0) epsLin range_delta_zero m).finrank_eq]
    exact finrank_ext_ker_delta m 0 (m + 3) (by omega)

/-- The first twelve dimensions. -/
theorem genRank_table :
    (List.range 12).map genRank = [3, 4, 4, 4, 5, 6, 6, 6, 7, 8, 8, 8] := by decide

/-! ## Stem 5 -/

/-- The generators in stem `5`: internal degree minus homological degree equal to `5`. -/
theorem stem_five_iff (g : Gen) :
    tdeg g = sdeg g + 5 ↔ g = (0, q0) ∨ g = (0, q1) ∨ g = (0, q2) ∨ g = (0, q3) := by
  obtain ⟨k, t⟩ := g
  cases t <;> simp [tdeg, sdeg] <;> omega

/-- **Stem 5 has exactly one generator in each homological degree `0, 1, 2, 3` and none above.** -/
theorem card_stem_five (s : ℕ) :
    ((gensF s).filter fun g => tdeg g = s + 5).card = if s ≤ 3 then 1 else 0 := by
  have key : (gensF s).filter (fun g => tdeg g = s + 5)
      = ({(0, q0), (0, q1), (0, q2), (0, q3)} : Finset Gen).filter fun g => sdeg g = s := by
    ext g
    simp only [Finset.mem_filter, mem_gensF, Finset.mem_insert, Finset.mem_singleton]
    rw [← stem_five_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
  rw [key]
  rcases s with _ | _ | _ | _ | s
  · decide
  · decide
  · decide
  · decide
  · rw [Finset.filter_eq_empty_iff.2, Finset.card_empty, ite_eq_right (by omega)]
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp only [sdeg] <;> omega

/-- **The `h₀` tower in stem 5.** The differential of each stem-5 generator of homological degree
`1, 2, 3` has coefficient `Sq¹` at the stem-5 generator one degree below. -/
theorem stem_five_h0_tower :
    dGen (0, q1) (0, q0) = E 1 ∧ dGen (0, q2) (0, q1) = E 1 ∧ dGen (0, q3) (0, q2) = E 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [dGen]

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
