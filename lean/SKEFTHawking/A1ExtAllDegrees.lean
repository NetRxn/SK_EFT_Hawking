import SKEFTHawking.A1ExtLowDegrees
import SKEFTHawking.A1PeriodicResolution

/-!
# Derived `Ext` over the opposite of `A(1)` in every degree

`derived_ext_finrank`: for every `n`, Mathlib's derived `Ext n` of the trivial module over the
opposite of `A(1)` has `F₂`-dimension `extRank n`, which is `2⌊n/4⌋ + 1` when `4 ∣ n` and
`2⌊n/4⌋ + 2` otherwise: `1, 2, 2, 2, 3, 4, 4, 4, 5, 6, …`. The trivial module and the `Ext`
instance are those of `A1ExtLowDegrees`.

## Route

`A1PeriodicResolution` gives a free resolution that is exact in every degree. Here its degree
pieces become free modules `PD s` on the finite sets of generators of degree `s`, with
differentials `delta s`. Minimality (`hom_kills_ker_delta`: every coefficient of a boundary lies
in the augmentation ideal) makes the differentials of the `Hom` complex vanish, and dimension
shifting through the syzygies identifies `Extⁿ` with `Hom(PD n, F₂)` for `n ≥ 2`. Degrees `0`
and `1` are the theorems of `A1ExtLowDegrees`. The generator count is `card_gensF`.

## Scope

In the basis `E` the opposite algebra `A1op` has the standard Milnor product (`E 1 * E 2 = E 3`, that
is `Sq¹Sq² = Sq³`), because the matrix product of `A1sub` is the reverse one. So `A1op` is `A(1)` in the
usual convention.

Ungraded and additive only: the total dimension in each homological degree. No internal grading,
no products, no naturality of the identifications. The dimensions agree with the known ring
`F₂[h₀, h₁, a, b]/(h₀h₁, h₁³, h₁a, a² − h₀²b)`, which is neither constructed nor proved here.
-/

namespace SKEFTHawking.A1.Periodic

open CategoryTheory CategoryTheory.Abelian SKEFTHawking.A1 SKEFTHawking.A1.Derived Finsupp Typ

-- The trivial-module instances of `A1ExtLowDegrees`, reused so that statements here and there
-- are about the same objects.
attribute [local instance] Derived.instHasExtModuleCatA1op Derived.instModuleA1opF2
  Derived.instSMulCommClassA1opF2

/-! ## Counting generators -/

/-- The non-`x` generator at remainder `r ≥ 1` within a period. -/
def other : ℕ → Typ
  | 0 => y
  | 1 => y
  | 2 => z
  | r + 3 => w r

theorem other_ne_x (r n : ℕ) : other r ≠ x n := by
  rcases r with _ | _ | _ | r <;> simp [other]

theorem other_eq_y (r : ℕ) : other r = y ↔ r ≤ 1 := by
  rcases r with _ | _ | _ | r <;> simp [other]

theorem other_eq_z (r : ℕ) : other r = z ↔ r = 2 := by
  rcases r with _ | _ | _ | r <;> simp [other]

theorem other_eq_w (r n : ℕ) : other r = w n ↔ r = n + 3 := by
  rcases r with _ | _ | _ | r <;> simp [other]

/-- The generators of degree `s`, as a finite set. -/
def gensF (s : ℕ) : Finset Gen :=
  (Finset.range (s / 4 + 1)).image (fun k => (k, x (s - 4 * k))) ∪
    ((Finset.range (s / 4 + 1)).filter fun k => 4 * k < s).image
      (fun k => (k, other (s - 4 * k)))

theorem mem_gensF (s : ℕ) (g : Gen) : g ∈ gensF s ↔ sdeg g = s := by
  obtain ⟨k, t⟩ := g
  cases t with
  | x n =>
    simp only [gensF, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
      Prod.mk.injEq, Typ.x.injEq, sdeg, other_ne_x, and_false, exists_false, or_false]
    constructor
    · rintro ⟨a, ha, rfl, rfl⟩; omega
    · intro h; exact ⟨k, by omega, rfl, by omega⟩
  | y =>
    simp only [gensF, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
      Prod.mk.injEq, reduceCtorEq, sdeg, other_eq_y, and_false, exists_false, false_or]
    constructor
    · rintro ⟨a, ⟨ha, ha'⟩, rfl, hr⟩; omega
    · intro h; exact ⟨k, ⟨by omega, by omega⟩, rfl, by omega⟩
  | z =>
    simp only [gensF, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
      Prod.mk.injEq, reduceCtorEq, sdeg, other_eq_z, and_false, exists_false, false_or]
    constructor
    · rintro ⟨a, ⟨ha, ha'⟩, rfl, hr⟩; omega
    · intro h; exact ⟨k, ⟨by omega, by omega⟩, rfl, by omega⟩
  | w n =>
    simp only [gensF, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
      Prod.mk.injEq, reduceCtorEq, sdeg, other_eq_w, and_false, exists_false, false_or]
    constructor
    · rintro ⟨a, ⟨ha, ha'⟩, rfl, hr⟩; omega
    · intro h; exact ⟨k, ⟨by omega, by omega⟩, rfl, by omega⟩

/-- The rank of the resolution in degree `n`, and the dimension of `Extⁿ`. -/
def extRank (n : ℕ) : ℕ := 2 * (n / 4) + if n % 4 = 0 then 1 else 2

theorem card_gensF (s : ℕ) : (gensF s).card = extRank s := by
  have hfilter : ((Finset.range (s / 4 + 1)).filter fun k => 4 * k < s)
      = Finset.range (if s % 4 = 0 then s / 4 else s / 4 + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    split_ifs <;> omega
  have hdisj : Disjoint ((Finset.range (s / 4 + 1)).image (fun k => (k, x (s - 4 * k))))
      (((Finset.range (s / 4 + 1)).filter fun k => 4 * k < s).image
        (fun k => (k, other (s - 4 * k)))) := by
    rw [Finset.disjoint_left]
    intro g hg hg'
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨b, _, hb⟩ := Finset.mem_image.1 hg'
    exact other_ne_x _ _ (Prod.mk.inj hb).2
  rw [gensF, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).1),
    Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).1), hfilter,
    Finset.card_range, Finset.card_range, extRank]
  split_ifs <;> omega

noncomputable instance (s : ℕ) : Fintype ↥{g : Gen | sdeg g = s} :=
  Fintype.ofFinset (gensF s) (mem_gensF s)

theorem card_GenS (s : ℕ) : Fintype.card ↥{g : Gen | sdeg g = s} = extRank s := by
  rw [Fintype.card_ofFinset, card_gensF]

/-! ## The resolution as module maps between the degree pieces -/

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

/-- The augmentation on the total module, as a module map to the trivial module. -/
noncomputable def epsA : Pt →ₗ[A1op] F2 where
  toFun p := augRing (p (0, x 0))
  map_add' p q := by simp
  map_smul' a p := by
    change augRing (a * p (0, x 0)) = augRing a * augRing (p (0, x 0))
    exact map_mul _ _ _

theorem epsA_eq (p : Pt) : epsA p = epsT p := rfl

/-- The augmentation `P 0 → F₂`. -/
noncomputable def epsLin : PD 0 →ₗ[A1op] F2 := epsA ∘ₗ incl 0

theorem epsLin_surjective : Function.Surjective epsLin := by
  intro c
  have hc : c = 0 ∨ c = 1 := by revert c; decide
  rcases hc with rfl | rfl
  · exact ⟨0, map_zero _⟩
  · have hmem : (single (0, x 0) (E 0) : Pt) ∈ Pdeg 0 := single_mem_Pdeg rfl _
    refine ⟨toPD 0 ⟨single (0, x 0) (E 0), hmem⟩, ?_⟩
    refine (congrArg epsA (incl_toPD _ hmem)).trans ?_
    change augRing ((single (0, x 0) (E 0) : Pt) (0, x 0)) = 1
    simp [augRing_E]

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
    change epsA (incl 0 (delta 0 q)) = 0
    rw [incl_delta, epsA_eq, epsT_d]
  · intro hp
    obtain ⟨q, hq, hdq⟩ := exact_zero _ (incl_mem p) (LinearMap.mem_ker.1 hp)
    refine ⟨toPD 1 ⟨q, hq⟩, ?_⟩
    apply incl_injective
    rw [incl_delta, incl_toPD, hdq]

instance (s : ℕ) : Projective (ModuleCat.of A1op (PD s)) := by
  infer_instance

/-! ## Minimality -/

theorem aug_dGen (g g' : Gen) : augRing (dGen g g') = 0 := by
  obtain ⟨k, t⟩ := g
  rcases k with _ | k <;> cases t with
  | x n =>
    rcases n with _ | n <;> simp only [dGen, corr, Finsupp.add_apply, Finsupp.single_apply,
      Finsupp.zero_apply, map_add] <;> (try split_ifs) <;> simp [augRing_E]
  | y => simp only [dGen, Finsupp.single_apply]; split_ifs <;> simp [augRing_E]
  | z =>
    simp only [dGen, Finsupp.add_apply, Finsupp.single_apply, map_add]
    split_ifs <;> simp [augRing_E]
  | w n =>
    rcases n with _ | n <;> simp only [dGen, Finsupp.add_apply, Finsupp.single_apply, map_add] <;>
      split_ifs <;> simp [augRing_E]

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

/-- **Minimality.** A map `P (s + 1) → F₂` kills the kernel of the differential. -/
theorem hom_kills_ker_delta (s : ℕ) (φ : PD (s + 1) →ₗ[A1op] F2) (p : PD (s + 1))
    (hp : p ∈ LinearMap.ker (delta s)) : φ p = 0 := by
  rw [← range_delta_succ] at hp
  obtain ⟨q, rfl⟩ := hp
  classical
  let ψ : Pt →ₗ[A1op] F2 :=
    φ ∘ₗ (toPD (s + 1)).toLinearMap ∘ₗ Finsupp.restrictDom A1op A1op {g | sdeg g = s + 1}
  have hψ : ψ (d (incl (s + 2) q)) = φ (delta (s + 1) q) := by
    change φ (toPD (s + 1) (Finsupp.restrictDom A1op A1op {g | sdeg g = s + 1}
      (d (incl (s + 2) q)))) = _
    congr 1
    apply incl_injective
    rw [incl_delta]
    have hmem : d (incl (s + 2) q) ∈ Pdeg (s + 1) := d_mem_Pdeg (incl_mem q)
    have hr : Finsupp.restrictDom A1op A1op {g | sdeg g = s + 1} (d (incl (s + 2) q))
        = ⟨d (incl (s + 2) q), hmem⟩ := by
      apply Subtype.ext
      rw [Finsupp.restrictDom_apply]
      exact (Finsupp.filter_eq_self_iff _ _).2 fun g hg => by
        by_contra hne
        exact hg ((Finsupp.mem_supported' A1op _).1 hmem g hne)
    rw [hr]
    exact incl_toPD _ hmem
  rw [← hψ]
  exact total_hom_kills ψ _ (aug_d _)

/-- Maps from the free module `P s` to `F₂` form a space of dimension the number of generators. -/
theorem finrank_hom_PD (s : ℕ) : Module.finrank F2 (PD s →ₗ[A1op] F2) = extRank s := by
  let c := LinearEquiv.funCongrLeft A1op A1op (Fintype.equivFin (GenS s))
  let e : (PD s →ₗ[A1op] F2) ≃ₗ[F2] ((Fin (Fintype.card (GenS s)) → A1op) →ₗ[A1op] F2) :=
    precompEquiv c.toLinearMap c.surjective (fun f z x hzx => by
      have hzx' : z = x := c.injective hzx
      rw [hzx'])
  rw [e.finrank_eq, finrank_hom_free, card_GenS]

/-! ## Dimension shifting along the resolution -/

section Shift

variable {M N W : Type} [AddCommGroup M] [Module A1op M] [AddCommGroup N] [Module A1op N]
  [AddCommGroup W] [Module A1op W]

/-- `Ext¹(ker g, F₂) ≅ Hom(ker f, F₂)` for an exact pair `f, g` out of a projective module all of
whose maps to `F₂` kill `ker f`. -/
noncomputable def extFirstOfProjective (f : M →ₗ[A1op] N) (g : N →ₗ[A1op] W)
    (h : LinearMap.range f = LinearMap.ker g) [hM : Projective (ModuleCat.of A1op M)]
    (hkill : ∀ (φ : M →ₗ[A1op] F2) (x : M), x ∈ LinearMap.ker f → φ x = 0) :
    (ModuleCat.of A1op (LinearMap.ker f) ⟶ trivialModule) ≃ₗ[F2]
      Ext (ModuleCat.of A1op (LinearMap.ker g)) trivialModule 1 := by
  letI : Projective (syzygySequence f g h).X₂ := hM
  apply extFirst (syzygySequence_shortExact f g h) trivialModule
  intro φ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (x : LinearMap.ker f)
  exact hkill φ.hom x.1 x.2

/-- Dimension shifting along `ker f → M → ker g` with `M` projective. -/
noncomputable def shiftOfProjective (f : M →ₗ[A1op] N) (g : N →ₗ[A1op] W)
    (h : LinearMap.range f = LinearMap.ker g) [hM : Projective (ModuleCat.of A1op M)] (n : ℕ) :
    Ext (ModuleCat.of A1op (LinearMap.ker f)) trivialModule (n + 1) ≃ₗ[F2]
      Ext (ModuleCat.of A1op (LinearMap.ker g)) trivialModule (n + 2) := by
  letI : Projective (syzygySequence f g h).X₂ := hM
  exact extShift (syzygySequence_shortExact f g h) trivialModule n

end Shift

/-- Dimension shifting along `ker ε → P 0 → F₂`. -/
noncomputable def epsShift (n : ℕ) :
    Ext (ModuleCat.of A1op (LinearMap.ker epsLin)) trivialModule (n + 1) ≃ₗ[F2]
      Ext trivialModule trivialModule (n + 2) := by
  letI : Projective (kernelSequence epsLin).X₂ :=
    (inferInstance : Projective (ModuleCat.of A1op (PD 0)))
  exact extShift (kernelSequence_shortExact epsLin epsLin_surjective) trivialModule n

theorem finrank_ext_ker_delta_one (i : ℕ) :
    Module.finrank F2 (Ext (ModuleCat.of A1op (LinearMap.ker (delta i))) trivialModule 1)
      = extRank (i + 3) := by
  let e := (extFirstOfProjective (delta (i + 1)) (delta i) (range_delta_succ i)
    (hom_kills_ker_delta (i + 1))).symm.trans (ModuleCat.homLinearEquiv.trans
      (homSyzygyEquiv (delta (i + 2)) (delta (i + 1)) (range_delta_succ (i + 1))
        (hom_kills_ker_delta (i + 2))))
  exact e.finrank_eq.trans (finrank_hom_PD (i + 3))

theorem finrank_ext_ker_delta (j : ℕ) : ∀ i m : ℕ, m = i + j + 3 →
    Module.finrank F2 (Ext (ModuleCat.of A1op (LinearMap.ker (delta i))) trivialModule (j + 1))
      = extRank m := by
  induction j with
  | zero =>
    intro i m hm
    subst hm
    exact finrank_ext_ker_delta_one i
  | succ j ih =>
    intro i m hm
    rw [← (shiftOfProjective (delta (i + 1)) (delta i) (range_delta_succ i) j).finrank_eq]
    exact ih (i + 1) m (by omega)

/-- **The dimension of `Extⁿ(F₂, F₂)` over the opposite of `A(1)`, in every degree.** Mathlib's derived `Ext` of
the trivial module over the opposite of `A(1)` has `F₂`-dimension `2⌊n/4⌋ + 1` when `4 ∣ n` and
`2⌊n/4⌋ + 2` otherwise. Ungraded: this is the total dimension in homological degree `n`, with no
internal grading and no products. -/
theorem derived_ext_finrank (n : ℕ) :
    Module.finrank F2 (Ext trivialModule trivialModule n) = extRank n := by
  rcases n with _ | _ | _ | m
  · exact derived_ext_zero_finrank
  · exact derived_ext_one_finrank
  · let e := (epsShift 0).symm.trans
      ((extFirstOfProjective (delta 0) epsLin range_delta_zero (hom_kills_ker_delta 0)).symm.trans
        (ModuleCat.homLinearEquiv.trans
          (homSyzygyEquiv (delta 1) (delta 0) (range_delta_succ 0) (hom_kills_ker_delta 1))))
    exact e.finrank_eq.trans (finrank_hom_PD 2)
  · rw [← (epsShift (m + 1)).finrank_eq,
      ← (shiftOfProjective (delta 0) epsLin range_delta_zero m).finrank_eq]
    exact finrank_ext_ker_delta m 0 (m + 3) (by omega)

/-- The first sixteen dimensions: `1, 2, 2, 2, 3, 4, 4, 4, 5, 6, 6, 6, 7, 8, 8, 8`. -/
theorem extRank_table :
    (List.range 16).map extRank = [1, 2, 2, 2, 3, 4, 4, 4, 5, 6, 6, 6, 7, 8, 8, 8] := by
  decide

/-- **Periodicity of the dimensions.** `dim Extⁿ⁺⁴ = dim Extⁿ + 2` for every `n`. -/
theorem derived_ext_finrank_add_four (n : ℕ) :
    Module.finrank F2 (Ext trivialModule trivialModule (n + 4))
      = Module.finrank F2 (Ext trivialModule trivialModule n) + 2 := by
  rw [derived_ext_finrank, derived_ext_finrank, extRank, extRank]
  have h4 : (n + 4) / 4 = n / 4 + 1 := by omega
  have hm : (n + 4) % 4 = n % 4 := by omega
  rw [h4, hm]
  omega

/-- The degree-five value as a special case. It is the same value as
`a1op_derived_ext_five_finrank` in `A1ExtFiveDerived`, which is stated for that module's own copy
of the trivial module; the two statements are not compared here. -/
theorem derived_ext_five_finrank :
    Module.finrank F2 (Ext trivialModule trivialModule 5) = 4 :=
  derived_ext_finrank 5

end SKEFTHawking.A1.Periodic
