import SKEFTHawking.LatticeGauge.LinkAverageBound

/-!
# Wilson loop bounds from links on both sides and on the perimeter

`LinkAverageBound.height_bound'` averages one link per time layer on one vertical side of a loop
and gives `|⟨W⟩| ≤ m(8 βv) ^ n`. Here all links in a selected set are averaged at once. This is
possible when no two of them lie in a common face, because the log-weight is then a sum of one term
per selected link once all other links are fixed. For the finite anisotropic SU(2) Wilson law in
the periodic box with `L` sites per direction, and a loop of width `R` and height `n`:

* `two_rail_bound`: `|⟨W⟩| ≤ m(8 βv) ^ (2 n)` for `2 ≤ R`, `R + 2 ≤ L`, `n ≤ L`, `βv ≥ 0` and every
  real `βh`. The case `n = L`, where the two horizontal sides coincide, is included.
* `perimeter_bound`: `|⟨W⟩| ≤ m(8 βv) ^ (2 n - 2) * m(4 βh + 4 βv) ^ (2 R - 2)` for `2 ≤ R, n`,
  `R + 2 ≤ L`, `n + 2 ≤ L` and `βh, βv ≥ 0`. One link per corner is left out: the lower link of the
  side at `R`, the upper link of the side at zero, the first link of the bottom and the last link of
  the top. Neither this bound nor `two_rail_bound` dominates, since two vertical links are given up.
  For `R = n = 2` the bounds of `two_rail_bound` and `perimeter_bound` are about `0.231` and `0.463`
  at `βh = 20`, `βv = 0.5`, and about `0.829` and `0.762` at `βh = 0.2`, `βv = 4`.
* `one_sub_linkBound_ge`: `1 - m(x) ≥ (5 - √13) / (2 x)` for `x ≥ 1`, with equality at `x = 1`. The
  comparison `m(x) < tanh x` is `LinkAverage.linkBound_lt_tanh`, and `two_rail_factor_lt` compares
  the factor of both sides with that of `CoarseWilson.height_bound`.
* `small_width_two_sided`, `area_law_two_sided`: the conditional area law of `CoarseWilson` with the
  larger rate `twoSidedRate`, under the same hypothesis `Transmission` for wide loops.

Why the condition on the width. For `R = 1` the two vertical links of a time layer lie in one face
and are not independent given the rest. For `R + 1 = L` they lie in one face across the periodic
seam. The condition `2 R ≤ L` of `height_bound'` implies `R + 2 ≤ L` when `R ≥ 2`.

Scope. All unconditional bounds decay with the height or the perimeter, not with the area, except at
widths below a fixed cutoff, where the two are comparable. They are no evidence for the area law
itself, and `Transmission` is not proved here.

Prior work: bounds of this kind are classical, see B. Simon and L. G. Yaffe, Phys. Lett. B 115
(1982) 145, and S. Chatterjee, arXiv:2006.16229, Lemma 12.3. No novelty is claimed.
-/

open MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace SKEFTHawking.LatticeGauge.TwoSidedLink

open SKEFTHawking.ADW.FiniteGrassmannCoframe (SU2)
open SKEFTHawking.ADW.FiniteGrassmannDiracBerezin (su2Haar)
open LinkAverage

open private Affine Affine.mono Affine.const Affine.add Affine.mul_left Affine.sum Affine.face
  Affine.face_inv Affine.norm_le integrable_cont cont_val
  from SKEFTHawking.LatticeGauge.LinkAverageBound

attribute [local instance] LinkAverage.su2Haar_isHaar LinkAverage.su2Haar_rightInvariant

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## Averaging several links that do not interact -/

section Average

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The mean of the link `l` at fixed values of all other links. -/
private def mean (S : (I → SU2) → ℝ) (l : I) (z : I → SU2) : M₂ :=
  (∫ g, Real.exp (S (Function.update z l g)) ∂su2Haar)⁻¹ •
    ∫ g : SU2, Real.exp (S (Function.update z l g)) • g.val ∂su2Haar

/-- Replace the links in `T` by their means. -/
private def averaged (S : (I → SU2) → ℝ) (T : Finset I) (z : I → SU2) (l : I) : M₂ :=
  if l ∈ T then mean S l z else (z l).val

/-- Average one coordinate first. -/
private theorem average_coord (l : I) {G : (I → SU2) → ℝ} (hG : Continuous G) :
    ∫ z, G z ∂Measure.pi (fun _ : I ↦ su2Haar) =
      ∫ z, ∫ g, G (Function.update z l g) ∂su2Haar ∂Measure.pi fun _ : I ↦ su2Haar := by
  have he (z : I → SU2) (g : SU2) :
      Function.update z l (g * z l) = Function.update (1 : I → SU2) l g * z := by
    funext k
    by_cases h : k = l
    · subst h; simp
    · simp [h]
  have hr (z : I → SU2) : ∫ g, G (Function.update z l g) ∂su2Haar =
      ∫ g, G (Function.update (1 : I → SU2) l g * z) ∂su2Haar := by
    rw [← integral_mul_right_eq_self (fun g ↦ G (Function.update z l g)) (z l)]
    simp only [he]
  have hc : Continuous fun p : (I → SU2) × SU2 ↦ G (Function.update (1 : I → SU2) l p.2 * p.1) :=
    hG.comp ((continuous_const.update l continuous_snd).mul continuous_fst)
  simp only [hr]
  rw [integral_integral_swap (f := fun z g ↦ G (Function.update (1 : I → SU2) l g * z))
    (integrable_cont hc)]
  simp only [integral_mul_left_eq_self, integral_const, probReal_univ, one_smul]

variable {S : (I → SU2) → ℝ}

omit [Fintype I] in
private theorem weight_pos (hS : Continuous S) (l : I) (z : I → SU2) :
    0 < ∫ g, Real.exp (S (Function.update z l g)) ∂su2Haar :=
  integral_exp_pos (integrable_cont (Real.continuous_exp.comp
    (hS.comp (continuous_const.update l continuous_id))))

private theorem continuous_mean (hS : Continuous S) (l : I) : Continuous (mean S l) := by
  have hw : Continuous fun p : (I → SU2) × SU2 ↦ Real.exp (S (Function.update p.1 l p.2)) :=
    Real.continuous_exp.comp (hS.comp (continuous_fst.update l continuous_snd))
  have h1 : Continuous fun z ↦ ∫ g, Real.exp (S (Function.update z l g)) ∂su2Haar := by
    simpa using continuous_parametric_integral_of_continuous (μ := su2Haar) hw isCompact_univ
  have h2 : Continuous fun z ↦
      ∫ g : SU2, Real.exp (S (Function.update z l g)) • g.val ∂su2Haar := by
    simpa using continuous_parametric_integral_of_continuous (μ := su2Haar)
      (f := fun z (g : SU2) ↦ Real.exp (S (Function.update z l g)) • g.val)
      (hw.smul (cont_val.comp continuous_snd)) isCompact_univ
  exact (h1.inv₀ fun z ↦ (weight_pos hS l z).ne').smul h2

private theorem continuous_averaged (hS : Continuous S) (T : Finset I) :
    Continuous (averaged S T) := by
  refine continuous_pi fun l ↦ ?_
  unfold averaged
  split
  · exact continuous_mean hS l
  · exact cont_val.comp (continuous_apply l)

omit [Fintype I] in
/-- The mean of a link does not depend on that link. -/
private theorem mean_update_self (l : I) (z : I → SU2) (g : SU2) :
    mean S l (Function.update z l g) = mean S l z := by
  simp only [mean, Function.update_idem]

omit [Fintype I] in
/-- The mean of a link does not depend on a link that it does not interact with. -/
private theorem mean_update_of_add {l k : I} (z : I → SU2) (g : SU2)
    (h : ∀ h, S (Function.update (Function.update z k g) l h) + S z =
      S (Function.update z k g) + S (Function.update z l h)) :
    mean S l (Function.update z k g) = mean S l z := by
  have he (h' : SU2) : Real.exp (S (Function.update (Function.update z k g) l h')) =
      Real.exp (S (Function.update z k g) - S z) * Real.exp (S (Function.update z l h')) := by
    rw [← Real.exp_add]
    congr 1
    linarith [h h']
  have hp := Real.exp_pos (S (Function.update z k g) - S z)
  simp only [mean, he, mul_smul]
  rw [integral_const_mul, integral_smul, mul_inv, smul_smul, mul_right_comm,
    inv_mul_cancel₀ hp.ne', one_mul]

/-- Links that do not interact can be replaced by their means, one after the other. -/
private theorem integral_averaged (hS : Continuous S) {F : (I → M₂) → ℝ} (hF : Continuous F)
    (T : Finset I)
    (hadd : ∀ l ∈ T, ∀ k ∈ T, l ≠ k → ∀ z g h,
      S (Function.update (Function.update z k g) l h) + S z =
        S (Function.update z k g) + S (Function.update z l h))
    (hlin : ∀ l ∈ T, ∀ N, IsLinearMap ℝ fun A ↦ F (Function.update N l A)) :
    ∫ z, F (fun l ↦ (z l).val) * Real.exp (S z) ∂Measure.pi (fun _ : I ↦ su2Haar) =
      ∫ z, F (averaged S T z) * Real.exp (S z) ∂Measure.pi fun _ : I ↦ su2Haar := by
  induction T using Finset.induction_on with
  | empty =>
    have h (z : I → SU2) : averaged S ∅ z = fun l ↦ (z l).val :=
      funext fun l ↦ by simp [averaged]
    simp only [h]
  | insert l T hl ih =>
    have hm {a : I} (ha : a ∈ T) : a ∈ insert l T := Finset.mem_insert_of_mem ha
    rw [ih (fun a ha b hb ↦ hadd a (hm ha) b (hm hb)) fun a ha ↦ hlin a (hm ha)]
    have hc (T : Finset I) : Continuous fun z ↦ F (averaged S T z) * Real.exp (S z) :=
      (hF.comp (continuous_averaged hS T)).mul (Real.continuous_exp.comp hS)
    rw [average_coord l (hc T), average_coord l (hc (insert l T))]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hfix (a : I) (ha : a ∈ T) (g : SU2) :
        mean S a (Function.update z l g) = mean S a z :=
      mean_update_of_add z g fun h ↦ hadd a (hm ha) l (Finset.mem_insert_self _ _)
        (fun e ↦ hl (e ▸ ha)) z g h
    have h1 (g : SU2) : averaged S T (Function.update z l g) =
        Function.update (averaged S (insert l T) z) l g.val := by
      funext a
      by_cases ha : a = l
      · subst ha; simp [averaged, hl]
      · by_cases hT : a ∈ T <;> simp [averaged, ha, hT, hfix]
    have h2 (g : SU2) : averaged S (insert l T) (Function.update z l g) =
        Function.update (averaged S (insert l T) z) l (mean S l z) := by
      funext a
      by_cases ha : a = l
      · subst ha; simp [averaged, mean_update_self]
      · by_cases hT : a ∈ T <;> simp [averaged, ha, hT, hfix]
    have hl' := hlin l (Finset.mem_insert_self _ _) (averaged S (insert l T) z)
    let Λ := hl'.mk'.toContinuousLinearMap
    have hΛ (A : M₂) : F (Function.update (averaged S (insert l T) z) l A) = Λ A := rfl
    simp only [h1, h2, hΛ]
    have hi : Integrable (fun g : SU2 ↦ Real.exp (S (Function.update z l g)) • g.val) su2Haar :=
      integrable_cont ((Real.continuous_exp.comp
        (hS.comp (continuous_const.update l continuous_id))).smul cont_val)
    have h3 := Λ.integral_comp_comm hi
    simp only [map_smul, smul_eq_mul] at h3
    rw [integral_const_mul, mean, map_smul, smul_eq_mul, mul_right_comm,
      inv_mul_cancel₀ (weight_pos hS l z).ne', one_mul, ← h3]
    simp only [mul_comm]

/-- **Several links averaged at once.** The links in `T` do not interact, `F` is linear in each of
them, and the log-weight in each is affine with linear part of norm at most `k l`. -/
private theorem abs_integral_le (hS : Continuous S) {F : (I → M₂) → ℝ} (hF : Continuous F)
    (T : Finset I)
    (hadd : ∀ l ∈ T, ∀ k ∈ T, l ≠ k → ∀ z g h,
      S (Function.update (Function.update z k g) l h) + S z =
        S (Function.update z k g) + S (Function.update z l h))
    (hlin : ∀ l ∈ T, ∀ N, IsLinearMap ℝ fun A ↦ F (Function.update N l A))
    {k : I → ℝ} (hk : ∀ l ∈ T, ∀ z, Affine (k l) fun g ↦ S (Function.update z l g))
    {C : ℝ} (hC : ∀ N : I → M₂, (∀ l ∈ T, ‖N l‖ ≤ linkBound (2 * k l)) →
      (∀ l ∉ T, ‖N l‖ ≤ 1) → |F N| ≤ C) :
    |∫ z, F (fun l ↦ (z l).val) ∂(Measure.pi fun _ : I ↦ su2Haar).tilted S| ≤ C := by
  have hp : 0 < ∫ z, Real.exp (S z) ∂Measure.pi fun _ : I ↦ su2Haar :=
    integral_exp_pos (integrable_cont (Real.continuous_exp.comp hS))
  have h0 : ∫ z, F (fun l ↦ (z l).val) ∂(Measure.pi fun _ : I ↦ su2Haar).tilted S =
      (∫ z, F (fun l ↦ (z l).val) * Real.exp (S z) ∂Measure.pi fun _ : I ↦ su2Haar) /
        ∫ z, Real.exp (S z) ∂Measure.pi fun _ : I ↦ su2Haar := by
    rw [integral_tilted, ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [smul_eq_mul]; ring)
  rw [h0, integral_averaged hS hF T hadd hlin, abs_div, abs_of_pos hp, div_le_iff₀ hp,
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((integrable_cont (Real.continuous_exp.comp hS)).const_mul C) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right (hC _ (fun l hl ↦ ?_) fun l hl ↦ ?_) (Real.exp_pos _).le
  · have hw := weight_pos hS l z
    simp only [averaged, hl, ↓reduceIte, mean]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hw.le, inv_mul_le_iff₀ hw,
      mul_comm _ (linkBound _)]
    exact Affine.norm_le (hk l hl z)
  · simp only [averaged, hl, ↓reduceIte]
    exact CStarRing.norm_coe_unitary_le_one
      ⟨(z l).val, (Matrix.mem_specialUnitaryGroup_iff.mp (z l).property).1⟩

end Average

/-! ## The log-weight in one link -/

section Weight

open CoarseWilson WilsonSlab
open GaussianField (FinLatticeSites)

variable {L : ℕ}

/-- The link `l` lies on the boundary of the face `p`. -/
private def Touches (p : LatticePlaquette 3 L) (l : LatticeLink 3 L) : Prop :=
  ∃ k, p.boundaryLinks k = l

/-- Some face contains both links. -/
private def Share (l k : LatticeLink 3 L) : Prop := ∃ p, Touches p l ∧ Touches p k

private theorem Share.symm {l k : LatticeLink 3 L} (h : Share l k) : Share k l := by
  obtain ⟨p, h1, h2⟩ := h
  exact ⟨p, h2, h1⟩

private theorem shift_ne (hL : 2 ≤ L) (x : FinLatticeSites 3 L) (a : Fin 3) :
    siteShift 3 L x a ≠ x := by
  intro e
  have h := congrFun e a
  simp only [siteShift, Function.update_self, add_eq_left] at h
  exact Nat.not_dvd_of_pos_of_lt Nat.one_pos hL
    ((ZMod.natCast_eq_zero_iff 1 L).mp (by simpa using h))

private theorem boundary_injective (hL : 2 ≤ L) (p : LatticePlaquette 3 L) :
    Function.Injective p.boundaryLinks := by
  have hd := p.h_lt.ne
  have h1 := shift_ne hL p.site p.dir1
  have h2 := shift_ne hL p.site p.dir2
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp [LatticePlaquette.boundaryLinks, hd, hd.symm, h1, h2, h1.symm, h2.symm] at h ⊢

private def faceTrace (z : Field L) (p : LatticePlaquette 3 L) : ℝ :=
  (Matrix.trace (plaquetteHolonomy (G := SU2) z p).val).re

private theorem faceTrace_update_of_not {p : LatticePlaquette 3 L} {l : LatticeLink 3 L}
    (h : ¬Touches p l) (z : Field L) (g : SU2) :
    faceTrace (Function.update z l g) p = faceTrace z p := by
  have hk (k) : Function.update z l g (p.boundaryLinks k) = z (p.boundaryLinks k) :=
    Function.update_of_ne (fun e ↦ h ⟨k, e⟩) _ _
  simp only [faceTrace, plaquetteHolonomy, hk]

private theorem face_affine (hL : 2 ≤ L) {p : LatticePlaquette 3 L} {l : LatticeLink 3 L}
    (h : Touches p l) (z : Field L) :
    Affine 1 fun g ↦ faceTrace (Function.update z l g) p := by
  obtain ⟨k, rfl⟩ := h
  have hne (j) (hj : j ≠ k) (g : SU2) :
      Function.update z (p.boundaryLinks k) g (p.boundaryLinks j) = z (p.boundaryLinks j) :=
    Function.update_of_ne (fun e ↦ hj (boundary_injective hL p e)) _ _
  have key {A B : SU2} {ε : SU2 → SU2} (hε : Affine 1 fun g ↦ (Matrix.trace (A * ε g * B).val).re)
      (he : ∀ g, plaquetteHolonomy (G := SU2) (Function.update z (p.boundaryLinks k) g) p =
        A * ε g * B) :
      Affine 1 fun g ↦ faceTrace (Function.update z (p.boundaryLinks k) g) p := by
    simp only [faceTrace, he]
    exact hε
  let u := fun j ↦ z (p.boundaryLinks j)
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · refine key (Affine.face 1 (u 1 * (u 2)⁻¹ * (u 3)⁻¹)) fun g ↦ ?_
    simp only [plaquetteHolonomy, Function.update_self, hne 1 (by decide), hne 2 (by decide),
      hne 3 (by decide), u, one_mul, mul_assoc]
  · refine key (Affine.face (u 0) ((u 2)⁻¹ * (u 3)⁻¹)) fun g ↦ ?_
    simp only [plaquetteHolonomy, Function.update_self, hne 0 (by decide), hne 2 (by decide),
      hne 3 (by decide), u, mul_assoc]
  · refine key (Affine.face_inv (u 0 * u 1) (u 3)⁻¹) fun g ↦ ?_
    simp only [plaquetteHolonomy, Function.update_self, hne 0 (by decide), hne 1 (by decide),
      hne 3 (by decide), u]
  · refine key (Affine.face_inv (u 0 * u 1 * (u 2)⁻¹) 1) fun g ↦ ?_
    simp only [plaquetteHolonomy, Function.update_self, hne 0 (by decide), hne 1 (by decide),
      hne 2 (by decide), u, mul_one]

open scoped Classical in
private theorem term_affine (hL : 2 ≤ L) (p : LatticePlaquette 3 L) (l : LatticeLink 3 L)
    (z : Field L) {b : ℝ} (hb : 0 ≤ b ∨ ¬Touches p l) :
    Affine (b * if Touches p l then 1 else 0) fun g ↦
      b * (faceTrace (Function.update z l g) p - 2) := by
  by_cases h : Touches p l
  · have h1 := Affine.add (Affine.mul_left (hb.resolve_right (not_not.2 h)) (face_affine hL h z))
      (Affine.const (-(2 * b)))
    simp only [h, ↓reduceIte]
    convert h1 using 1
    · ring
    · funext g; ring
  · simp only [h, ↓reduceIte, mul_zero, faceTrace_update_of_not h]
    exact Affine.const _

private theorem not_touches {x : FinLatticeSites 3 L} {a b : Fin 3} {hab : a < b}
    {l : LatticeLink 3 L} (ha : l.dir ≠ a) (hb : l.dir ≠ b) : ¬Touches ⟨x, a, b, hab⟩ l := by
  rintro ⟨k, rfl⟩
  fin_cases k <;> simp [LatticePlaquette.boundaryLinks] at ha hb

variable [NeZero L]

open scoped Classical in
/-- For each pair of directions at most two faces contain a given link. -/
private theorem count_le (a b : Fin 3) (hab : a < b) (l : LatticeLink 3 L) :
    ∑ x : FinLatticeSites 3 L, (if Touches ⟨x, a, b, hab⟩ l then (1 : ℝ) else 0) ≤ 2 := by
  rw [Finset.sum_boole]
  let c := if l.dir = a then b else a
  have hsub : (Finset.univ.filter fun x : FinLatticeSites 3 L ↦ Touches ⟨x, a, b, hab⟩ l) ⊆
      insert l.site (Finset.univ.filter fun x ↦ siteShift 3 L x c = l.site) := by
    intro x hx
    obtain ⟨k, hk⟩ := (Finset.mem_filter.1 hx).2
    rw [Finset.mem_insert, Finset.mem_filter]
    subst hk
    fin_cases k <;> simp [LatticePlaquette.boundaryLinks, c, hab.ne']
  have h1 : (Finset.univ.filter fun x ↦ siteShift 3 L x c = l.site).card ≤ 1 := by
    refine Finset.card_le_one.2 fun u hu v hv ↦ ?_
    exact siteShift_injective c
      ((Finset.mem_filter.1 hu).2.trans (Finset.mem_filter.1 hv).2.symm)
  exact_mod_cast (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ h1))

private theorem cost_eq (βh βv : ℝ) (z : Field L) :
    -FiniteRarity.cost βh βv z = ∑ x, (βh * (faceTrace z ⟨x, 0, 1, by decide⟩ - 2) +
      (βv * (faceTrace z ⟨x, 0, 2, by decide⟩ - 2) +
        βv * (faceTrace z ⟨x, 1, 2, by decide⟩ - 2))) := by
  simp only [FiniteRarity.cost, faceTrace, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Total coupling of the four faces that contain a link. -/
private def strength (βh βv : ℝ) (l : LatticeLink 3 L) : ℝ :=
  if l.dir = 2 then 4 * βv else 2 * βh + 2 * βv

open scoped Classical in
private theorem weight_affine (hL : 2 ≤ L) {βh βv : ℝ} (hv : 0 ≤ βv) (l : LatticeLink 3 L)
    (hh : 0 ≤ βh ∨ l.dir = 2) (z : Field L) :
    Affine (strength βh βv l) fun g ↦ -FiniteRarity.cost βh βv (Function.update z l g) := by
  simp only [cost_eq]
  have h01 (x : FinLatticeSites 3 L) : 0 ≤ βh ∨ ¬Touches ⟨x, 0, 1, by decide⟩ l :=
    hh.imp_right fun h ↦ not_touches (by rw [h]; decide) (by rw [h]; decide)
  refine Affine.mono (Affine.sum Finset.univ fun x ↦ Affine.add (term_affine hL _ l z (h01 x))
    (Affine.add (term_affine hL _ l z (.inl hv)) (term_affine hL _ l z (.inl hv)))) ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have c01 := count_le 0 1 (by decide) l
  have c02 := count_le 0 2 (by decide) l
  have c12 := count_le 1 2 (by decide) l
  have hz {a b : Fin 3} (hab : a < b) (ha : l.dir ≠ a) (hb : l.dir ≠ b) :
      ∑ x : FinLatticeSites 3 L, (if Touches ⟨x, a, b, hab⟩ l then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by simp [not_touches ha hb]
  by_cases h2 : l.dir = 2
  · rw [hz (by decide : (0 : Fin 3) < 1) (by rw [h2]; decide) (by rw [h2]; decide), strength,
      ite_eq_left h2]
    nlinarith [mul_le_mul_of_nonneg_left c02 hv, mul_le_mul_of_nonneg_left c12 hv]
  · have hh' := hh.resolve_right h2
    rw [strength, ite_eq_right h2]
    have h3 := mul_le_mul_of_nonneg_left c01 hh'
    by_cases h0 : l.dir = 0
    · rw [hz (by decide : (1 : Fin 3) < 2) (by rw [h0]; decide) h2]
      linarith [mul_le_mul_of_nonneg_left c02 hv]
    · rw [hz (by decide : (0 : Fin 3) < 2) h0 h2]
      linarith [mul_le_mul_of_nonneg_left c12 hv]

/-- Two links with no common face do not interact. -/
private theorem weight_add (βh βv : ℝ) {l k : LatticeLink 3 L} (hlk : l ≠ k) (hs : ¬Share l k)
    (z : Field L) (g h : SU2) :
    -FiniteRarity.cost βh βv (Function.update (Function.update z k g) l h) +
        -FiniteRarity.cost βh βv z =
      -FiniteRarity.cost βh βv (Function.update z k g) +
        -FiniteRarity.cost βh βv (Function.update z l h) := by
  have hf (p : LatticePlaquette 3 L) :
      faceTrace (Function.update (Function.update z k g) l h) p + faceTrace z p =
        faceTrace (Function.update z k g) p + faceTrace (Function.update z l h) p := by
    by_cases hl : Touches p l
    · have hk : ¬Touches p k := fun hk ↦ hs ⟨p, hl, hk⟩
      rw [Function.update_comm hlk.symm, faceTrace_update_of_not hk, faceTrace_update_of_not hk,
        add_comm]
    · rw [faceTrace_update_of_not hl, faceTrace_update_of_not hl]
  simp only [cost_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  linear_combination βh * hf ⟨x, 0, 1, by decide⟩ + βv * hf ⟨x, 0, 2, by decide⟩ +
    βv * hf ⟨x, 1, 2, by decide⟩

private theorem continuous_cost (βh βv : ℝ) :
    Continuous fun z : Field L ↦ -FiniteRarity.cost βh βv z := by
  have hch : Continuous FiniteRarity.chord :=
    ADW.QuaternionSU2Sphere.sphereHomeomorphSU2.symm.continuous.dist continuous_const
  simp only [FiniteRarity.cost, FiniteRarity.trace_deficit, plaquetteHolonomy]
  fun_prop

end Weight

/-! ## The loop as a function of matrices -/

section Word

open CoarseWilson WilsonSlab
open GaussianField (FinLatticeSites)

/-- Ordered product of matrices. -/
private def word {n : ℕ} (X : Fin n → M₂) : M₂ := (List.ofFn X).prod

private theorem word_succ {n : ℕ} (X : Fin (n + 1) → M₂) :
    word X = X 0 * word fun i ↦ X i.succ := by
  simp [word, List.ofFn_succ]

private theorem rail_val {n : ℕ} (X : Fin n → unitary M₂) :
    (rail X : M₂) = word fun i ↦ (X i : M₂) := by
  induction n with
  | zero => simp [rail, word]
  | succ n ih =>
    rw [word_succ, ← ih fun i ↦ X i.succ]
    simp [rail, List.ofFn_succ]

private theorem continuous_word {n : ℕ} {B : Type*} [TopologicalSpace B] {X : Fin n → B → M₂}
    (hX : ∀ i, Continuous (X i)) : Continuous fun b ↦ word fun i ↦ X i b := by
  induction n with
  | zero => simp only [word, List.ofFn_zero, List.prod_nil]; exact continuous_const
  | succ n ih =>
    simp only [word_succ]
    exact (hX 0).mul (ih fun i ↦ hX _)

private theorem norm_word_le {n : ℕ} {X : Fin n → M₂} {b : Fin n → ℝ} (h : ∀ i, ‖X i‖ ≤ b i) :
    ‖word X‖ ≤ ∏ i, b i := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [word_succ, Fin.prod_univ_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul (h 0) (ih fun i ↦ h _) (norm_nonneg _)
      ((norm_nonneg _).trans (h 0)))

private theorem linear_mul_right {f : M₂ → M₂} (h : IsLinearMap ℝ f) (B : M₂) :
    IsLinearMap ℝ fun A ↦ f A * B :=
  ⟨fun x y ↦ by rw [h.map_add, add_mul], fun c x ↦ by rw [h.map_smul, smul_mul_assoc]⟩

private theorem linear_mul_left {f : M₂ → M₂} (h : IsLinearMap ℝ f) (B : M₂) :
    IsLinearMap ℝ fun A ↦ B * f A :=
  ⟨fun x y ↦ by rw [h.map_add, mul_add], fun c x ↦ by rw [h.map_smul, mul_smul_comm]⟩

private theorem linear_star {f : M₂ → M₂} (h : IsLinearMap ℝ f) :
    IsLinearMap ℝ fun A ↦ star (f A) :=
  ⟨fun x y ↦ by rw [h.map_add, star_add], fun c x ↦ by rw [h.map_smul, star_smul, star_trivial]⟩

private theorem linear_readout {f : M₂ → M₂} (h : IsLinearMap ℝ f) :
    IsLinearMap ℝ fun A ↦ readout (f A) :=
  ⟨fun x y ↦ by rw [h.map_add, readout, Matrix.trace_add, Complex.add_re, add_div]; rfl,
    fun c x ↦ by
      rw [h.map_smul, readout, Matrix.trace_smul, Complex.smul_re, smul_div_assoc]; rfl⟩

variable {I : Type*} [DecidableEq I]

private theorem word_const {n : ℕ} {e : Fin n → I} {l : I} (h : ∀ i, e i ≠ l) (N : I → M₂)
    (A : M₂) : (word fun i ↦ Function.update N l A (e i)) = word fun i ↦ N (e i) := by
  simp only [Function.update_of_ne (h _)]

/-- A product of distinct slots is linear in each slot. -/
private theorem word_linear {n : ℕ} {e : Fin n → I} (he : Function.Injective e) (i : Fin n)
    (N : I → M₂) : IsLinearMap ℝ fun A ↦ word fun j ↦ Function.update N (e i) A (e j) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [word_succ]
    cases i using Fin.cases with
    | zero =>
      have h (A : M₂) := word_const (e := fun j : Fin n ↦ e j.succ) (l := e 0)
        (fun j hj ↦ Fin.succ_ne_zero j (he hj)) N A
      simp only [h, Function.update_self]
      exact linear_mul_right ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ _
    | succ i =>
      have h : e 0 ≠ e i.succ := fun h ↦ Fin.succ_ne_zero i (he h).symm
      simp only [Function.update_of_ne h]
      exact linear_mul_left (ih (e := fun j ↦ e j.succ)
        (fun a b hab ↦ Fin.succ_injective _ (he hab)) i) _

end Word

/-! ## The links of the loop -/

section Loop

open CoarseWilson WilsonSlab
open GaussianField (FinLatticeSites)

variable {L : ℕ}

/-- The site at horizontal offset `a` and height `j`. -/
private def pt (o : FinLatticeSites 3 L) (a j : ℕ) : FinLatticeSites 3 L :=
  ![o 0 + a, o 1, o 2 + j]

/-- The vertical link at horizontal offset `a` and height `j`. -/
private def vert (o : FinLatticeSites 3 L) (a j : ℕ) : LatticeLink 3 L := ⟨pt o a j, 2⟩

/-- The horizontal link at offset `a` and height `j`. -/
private def horz (o : FinLatticeSites 3 L) (a j : ℕ) : LatticeLink 3 L := ⟨pt o a j, 0⟩

private theorem cast_eq {a b : ℕ} (h : (a : ZMod L) = b) (h1 : a < b + L) (h2 : b < a + L) :
    a = b := by
  have hd := (Nat.modEq_iff_dvd.1 ((ZMod.natCast_eq_natCast_iff a b L).1 h))
  have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
  omega

private theorem pt_inj {o : FinLatticeSites 3 L} {a b j k : ℕ} (h : pt o a j = pt o b k)
    (ha : a < b + L) (hb : b < a + L) (hj : j < k + L) (hk : k < j + L) : a = b ∧ j = k := by
  have h0 := congrFun h 0
  have h2 := congrFun h 2
  simp [pt] at h0 h2
  exact ⟨cast_eq h0 ha hb, cast_eq h2 hj hk⟩

private theorem touches_vert {o : FinLatticeSites 3 L} {a j : ℕ} {p : LatticePlaquette 3 L}
    (h : Touches p (vert o a j)) :
    (p.site 2 = o 2 + j) ∧
      (p.site 0 = o 0 + a ∨ (p.dir1 = 0 ∧ p.site 0 + 1 = o 0 + a)) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨y, c, e, hce⟩ := p
  have hc : c ≠ 2 := by omega
  have hs := congrArg LatticeLink.site hk
  have hd := congrArg LatticeLink.dir hk
  have h0 := congrFun hs 0
  have h2 := congrFun hs 2
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · exact absurd hd hc
  · simp only [LatticePlaquette.boundaryLinks, vert, pt, siteShift, Function.update_apply,
      hc.symm, ↓reduceIte] at h0 h2
    refine ⟨h2, ?_⟩
    by_cases h : c = 0
    · subst h
      exact .inr ⟨rfl, by simpa using h0⟩
    · simp only [Ne.symm h, ↓reduceIte] at h0
      exact .inl h0
  · exact absurd hd hc
  · exact ⟨h2, .inl h0⟩

private theorem touches_horz {o : FinLatticeSites 3 L} {a j : ℕ} {p : LatticePlaquette 3 L}
    (h : Touches p (horz o a j)) :
    p.dir1 = 0 ∧ (p.site 0 = o 0 + a) ∧
      (p.site 2 = o 2 + j ∨ p.site 2 + 1 = o 2 + j) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨y, c, e, hce⟩ := p
  have hc : e ≠ 0 := by omega
  have hs := congrArg LatticeLink.site hk
  have hd := congrArg LatticeLink.dir hk
  have h0 := congrFun hs 0
  have h2 := congrFun hs 2
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · exact ⟨hd, h0, .inl h2⟩
  · exact absurd hd hc
  · simp only [LatticePlaquette.boundaryLinks, horz, pt, siteShift, Function.update_apply,
      hc.symm, ↓reduceIte] at h0 h2
    refine ⟨hd, h0, ?_⟩
    by_cases h : e = 2
    · subst h
      exact .inr (by simpa using h2)
    · simp only [Ne.symm h, ↓reduceIte] at h2
      exact .inl h2
  · exact absurd hd hc

private theorem share_vert {o : FinLatticeSites 3 L} {a b j k : ℕ}
    (h : Share (vert o a j) (vert o b k)) (ha : a + 1 < L) (hb : b + 1 < L) (hj : j < L)
    (hk : k < L) : j = k ∧ (a = b ∨ a + 1 = b ∨ b + 1 = a) := by
  obtain ⟨p, h1, h2⟩ := h
  obtain ⟨t1, x1⟩ := touches_vert h1
  obtain ⟨t2, x2⟩ := touches_vert h2
  refine ⟨cast_eq (add_left_cancel (t1.symm.trans t2)) (by omega) (by omega), ?_⟩
  rcases x1 with x1 | ⟨-, x1⟩ <;> rcases x2 with x2 | ⟨-, x2⟩
  · exact .inl (cast_eq (add_left_cancel (x1.symm.trans x2)) (by omega) (by omega))
  · refine .inr (.inl (cast_eq (L := L) ?_ (by omega) (by omega)))
    push_cast
    linear_combination x2 - x1
  · refine .inr (.inr (cast_eq (L := L) ?_ (by omega) (by omega)))
    push_cast
    linear_combination x1 - x2
  · exact .inl (cast_eq (add_left_cancel (x1.symm.trans x2)) (by omega) (by omega))

private theorem share_horz {o : FinLatticeSites 3 L} {a b j k : ℕ}
    (h : Share (horz o a j) (horz o b k)) (ha : a < L) (hb : b < L) (hj : j + 1 < L)
    (hk : k + 1 < L) : a = b ∧ (j = k ∨ j + 1 = k ∨ k + 1 = j) := by
  obtain ⟨p, h1, h2⟩ := h
  obtain ⟨-, x1, t1⟩ := touches_horz h1
  obtain ⟨-, x2, t2⟩ := touches_horz h2
  refine ⟨cast_eq (add_left_cancel (x1.symm.trans x2)) (by omega) (by omega), ?_⟩
  rcases t1 with x1 | x1 <;> rcases t2 with x2 | x2
  · exact .inl (cast_eq (add_left_cancel (x1.symm.trans x2)) (by omega) (by omega))
  · refine .inr (.inl (cast_eq (L := L) ?_ (by omega) (by omega)))
    push_cast
    linear_combination x2 - x1
  · refine .inr (.inr (cast_eq (L := L) ?_ (by omega) (by omega)))
    push_cast
    linear_combination x1 - x2
  · exact .inl (cast_eq (add_left_cancel (x1.symm.trans x2)) (by omega) (by omega))

private theorem share_vert_horz {o : FinLatticeSites 3 L} {a b j k : ℕ}
    (h : Share (vert o a j) (horz o b k)) (ha : a < L) (hb : b + 1 < L) (hj : j + 1 < L)
    (hk : k < L) : (a = b ∨ a = b + 1) ∧ (k = j ∨ k = j + 1) := by
  obtain ⟨p, h1, h2⟩ := h
  obtain ⟨t1, x1⟩ := touches_vert h1
  obtain ⟨-, x2, t2⟩ := touches_horz h2
  constructor
  · rcases x1 with x1 | ⟨-, x1⟩
    · exact .inl (cast_eq (add_left_cancel (x1.symm.trans x2)) (by omega) (by omega))
    · refine .inr (cast_eq (L := L) ?_ (by omega) (by omega))
      push_cast
      linear_combination x2 - x1
  · rcases t2 with t2 | t2
    · exact .inl (cast_eq (add_left_cancel (t2.symm.trans t1)) (by omega) (by omega))
    · refine .inr (cast_eq (L := L) ?_ (by omega) (by omega))
      push_cast
      linear_combination t1 - t2

/-- The loop of `CoarseWilson.loop` as a function of arbitrary matrices on the links. -/
private def matLoop (o : FinLatticeSites 3 L) (R n : ℕ) (N : LatticeLink 3 L → M₂) : ℝ :=
  readout ((word fun i : Fin R ↦ N (horz o i.val 0)) *
    ((word fun j : Fin n ↦ N (vert o R j.val)) * star (word fun i : Fin R ↦ N (horz o i.val n)) *
      star (word fun j : Fin n ↦ N (vert o 0 j.val))))

private theorem loop_eq (o : FinLatticeSites 3 L) (R n : ℕ) (H : Field L) :
    loop o R n H = matLoop o R n fun l ↦ (H l).val := by
  have hv (a j : ℕ) : vertical o j ((a : ℤ), 0) = vert o a j := by
    simp [vertical, vert, pt]
  have hv0 (j : ℕ) : vertical o j (0, 0) = vert o 0 j := by simpa using hv 0 j
  simp only [loop, matLoop, rectangle, across, hv, hv0, Unitary.coe_star, rail_val]
  rfl

private theorem continuous_matLoop (o : FinLatticeSites 3 L) (R n : ℕ) :
    Continuous (matLoop o R n) := by
  have hr : Continuous (readout (ι := Fin 2)) := by unfold readout; fun_prop
  have hw {m : ℕ} (e : Fin m → LatticeLink 3 L) :
      Continuous fun N : LatticeLink 3 L → M₂ ↦ word fun i ↦ N (e i) :=
    continuous_word (X := fun i (N : LatticeLink 3 L → M₂) ↦ N (e i)) fun i ↦ continuous_apply _
  exact hr.comp ((hw _).mul (((hw _).mul (hw _).star).mul (hw _).star))

private theorem abs_matLoop_le (o : FinLatticeSites 3 L) {R n : ℕ} {N : LatticeLink 3 L → M₂}
    {b t : Fin R → ℝ} {r l : Fin n → ℝ} (hb : ∀ i, ‖N (horz o i.val 0)‖ ≤ b i)
    (ht : ∀ i, ‖N (horz o i.val n)‖ ≤ t i) (hr : ∀ j, ‖N (vert o R j.val)‖ ≤ r j)
    (hl : ∀ j, ‖N (vert o 0 j.val)‖ ≤ l j) :
    |matLoop o R n N| ≤ (∏ i, b i) * ((∏ j, r j) * (∏ i, t i) * ∏ j, l j) := by
  have h1 := norm_word_le hb
  have h2 := norm_word_le hr
  have h3 := norm_word_le ht
  have h4 := norm_word_le hl
  rw [← norm_star] at h3 h4
  have p1 := (norm_nonneg _).trans h1
  have p2 := (norm_nonneg _).trans h2
  have p3 := (norm_nonneg _).trans h3
  refine (abs_readout_le _).trans ((norm_mul_le _ _).trans ?_)
  refine mul_le_mul h1 ((norm_mul_le _ _).trans ?_) (norm_nonneg _) p1
  refine mul_le_mul ((norm_mul_le _ _).trans ?_) h4 (norm_nonneg _) (mul_nonneg p2 p3)
  exact mul_le_mul h2 h3 (norm_nonneg _) p2

private theorem vert_ne_horz (o : FinLatticeSites 3 L) (a b j k : ℕ) :
    vert o a j ≠ horz o b k := fun h ↦ by
  have := congrArg LatticeLink.dir h
  simp [vert, horz] at this

private theorem vert_inj {o : FinLatticeSites 3 L} {a b j k : ℕ} (h : vert o a j = vert o b k)
    (ha : a < L) (hb : b < L) (hj : j < L) (hk : k < L) : a = b ∧ j = k :=
  pt_inj (congrArg LatticeLink.site h) (by omega) (by omega) (by omega) (by omega)

private theorem horz_inj {o : FinLatticeSites 3 L} {a b j k : ℕ} (h : horz o a j = horz o b k)
    (ha : a < L) (hb : b < L) (hj : j < L) (hk : k < L) : a = b ∧ j = k :=
  pt_inj (congrArg LatticeLink.site h) (by omega) (by omega) (by omega) (by omega)

private theorem linear_right (o : FinLatticeSites 3 L) {R n j : ℕ} (hR0 : 0 < R) (hR : R < L)
    (hn : n ≤ L) (hj : j < n) (N : LatticeLink 3 L → M₂) :
    IsLinearMap ℝ fun A ↦ matLoop o R n (Function.update N (vert o R j) A) := by
  have hw := word_linear (e := fun k : Fin n ↦ vert o R k.val)
    (fun a b h ↦ Fin.ext (vert_inj h hR hR (by omega) (by omega)).2) ⟨j, hj⟩ N
  have h1 (t : ℕ) (A : M₂) := word_const (e := fun i : Fin R ↦ horz o i.val t)
    (fun i ↦ (vert_ne_horz o R i.val j t).symm) N A
  have h2 (A : M₂) := word_const (e := fun k : Fin n ↦ vert o 0 k.val) (l := vert o R j)
    (fun k h ↦ hR0.ne (vert_inj h (by omega) hR (by omega) (by omega)).1) N A
  simp only [matLoop, h1, h2]
  exact linear_readout (linear_mul_left (linear_mul_right (linear_mul_right hw _) _) _)

private theorem linear_left (o : FinLatticeSites 3 L) {R n j : ℕ} (hR0 : 0 < R) (hR : R < L)
    (hn : n ≤ L) (hj : j < n) (N : LatticeLink 3 L → M₂) :
    IsLinearMap ℝ fun A ↦ matLoop o R n (Function.update N (vert o 0 j) A) := by
  have hw := word_linear (e := fun k : Fin n ↦ vert o 0 k.val)
    (fun a b h ↦ Fin.ext (vert_inj h (by omega) (by omega) (by omega) (by omega)).2) ⟨j, hj⟩ N
  have h1 (t : ℕ) (A : M₂) := word_const (e := fun i : Fin R ↦ horz o i.val t)
    (fun i ↦ (vert_ne_horz o 0 i.val j t).symm) N A
  have h2 (A : M₂) := word_const (e := fun k : Fin n ↦ vert o R k.val) (l := vert o 0 j)
    (fun k h ↦ hR0.ne' (vert_inj h hR (by omega) (by omega) (by omega)).1) N A
  simp only [matLoop, h1, h2]
  exact linear_readout (linear_mul_left (linear_mul_left (linear_star hw) _) _)

private theorem linear_bottom (o : FinLatticeSites 3 L) {R n i : ℕ} (hR : R ≤ L) (hn0 : 0 < n)
    (hn : n < L) (hi : i < R) (N : LatticeLink 3 L → M₂) :
    IsLinearMap ℝ fun A ↦ matLoop o R n (Function.update N (horz o i 0) A) := by
  have hw := word_linear (e := fun k : Fin R ↦ horz o k.val 0)
    (fun a b h ↦ Fin.ext (horz_inj h (by omega) (by omega) (by omega) (by omega)).1) ⟨i, hi⟩ N
  have h1 (t : ℕ) (A : M₂) := word_const (e := fun j : Fin n ↦ vert o t j.val)
    (fun j ↦ vert_ne_horz o t i j.val 0) N A
  have h2 (A : M₂) := word_const (e := fun k : Fin R ↦ horz o k.val n) (l := horz o i 0)
    (fun k h ↦ hn0.ne' (horz_inj h (by omega) (by omega) hn (by omega)).2) N A
  simp only [matLoop, h1, h2]
  exact linear_readout (linear_mul_right hw _)

private theorem linear_top (o : FinLatticeSites 3 L) {R n i : ℕ} (hR : R ≤ L) (hn0 : 0 < n)
    (hn : n < L) (hi : i < R) (N : LatticeLink 3 L → M₂) :
    IsLinearMap ℝ fun A ↦ matLoop o R n (Function.update N (horz o i n) A) := by
  have hw := word_linear (e := fun k : Fin R ↦ horz o k.val n)
    (fun a b h ↦ Fin.ext (horz_inj h (by omega) (by omega) hn hn).1) ⟨i, hi⟩ N
  have h1 (t : ℕ) (A : M₂) := word_const (e := fun j : Fin n ↦ vert o t j.val)
    (fun j ↦ vert_ne_horz o t i j.val n) N A
  have h2 (A : M₂) := word_const (e := fun k : Fin R ↦ horz o k.val 0) (l := horz o i n)
    (fun k h ↦ hn0.ne (horz_inj h (by omega) (by omega) (by omega) hn).2) N A
  simp only [matLoop, h1, h2]
  exact linear_readout (linear_mul_left (linear_mul_right (linear_mul_left (linear_star hw) _) _) _)

variable [NeZero L] [Fintype (LatticeLink 3 L)]

/-- The loop mean with a selected set of links averaged, no two of them in a common face. -/
private theorem loop_le_of_selected (hL : 2 ≤ L) (βh : ℝ) {βv : ℝ} (hv : 0 ≤ βv)
    (o : FinLatticeSites 3 L) (R n : ℕ) (T : Finset (LatticeLink 3 L))
    (hh : ∀ l ∈ T, 0 ≤ βh ∨ l.dir = 2) (hsep : ∀ l ∈ T, ∀ k ∈ T, l ≠ k → ¬Share l k)
    (hlin : ∀ l ∈ T, ∀ N, IsLinearMap ℝ fun A ↦ matLoop o R n (Function.update N l A))
    {C : ℝ} (hC : ∀ N : LatticeLink 3 L → M₂,
      (∀ l ∈ T, ‖N l‖ ≤ linkBound (2 * strength βh βv l)) → (∀ l ∉ T, ‖N l‖ ≤ 1) →
        |matLoop o R n N| ≤ C) :
    |∫ H, loop o R n H ∂gaugeLaw L βh βv| ≤ C := by
  simp only [loop_eq]
  exact abs_integral_le (continuous_cost βh βv) (continuous_matLoop o R n) T
    (fun l hl k hk hlk z g h ↦ weight_add βh βv hlk (hsep l hl k hk hlk) z g h) hlin
    (fun l hl z ↦ weight_affine hL hv l (hh l hl) z) hC

end Loop

/-! ## The bounds -/

section Bounds

/-- The factor of one averaged link is below one. -/
theorem linkBound_lt_one {x : ℝ} (hx : 0 ≤ x) : linkBound x < 1 := by
  refine (linkBound_le hx).trans_lt ?_
  rw [div_lt_one (by positivity)]
  linarith

open CoarseWilson
open GaussianField (FinLatticeSites)

variable {L n : ℕ} [NeZero L] [Fintype (LatticeLink 3 L)]

/-- **Both vertical sides.** If the width `R` satisfies `2 ≤ R` and `R + 2 ≤ L`, no face contains a
link of each vertical side, and the loop mean is at most `m(8 βv) ^ (2 n)`. The horizontal coupling
is arbitrary. This is decay in the height only and no evidence for the area law. -/
theorem two_rail_bound (βh : ℝ) {βv : ℝ} (hv : 0 ≤ βv) (o : FinLatticeSites 3 L) {R : ℕ}
    (hr : 2 ≤ R) (hR : R + 2 ≤ L) (hn : n ≤ L) :
    |∫ H, loop o R n H ∂gaugeLaw L βh βv| ≤ linkBound (8 * βv) ^ (2 * n) := by
  classical
  let T : Finset (LatticeLink 3 L) := Finset.univ.filter fun l ↦
    (∃ j < n, l = vert o R j) ∨ ∃ j < n, l = vert o 0 j
  have hT (l) : l ∈ T ↔ (∃ j < n, l = vert o R j) ∨ ∃ j < n, l = vert o 0 j := by simp [T]
  have hm1 := (linkBound_lt_one (show 0 ≤ 8 * βv by positivity)).le
  refine loop_le_of_selected (by omega) βh hv o R n T (fun l hl ↦ ?_) ?_ ?_ fun N h1 h2 ↦ ?_
  · rcases (hT l).1 hl with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ <;> exact .inr rfl
  · intro l hl k hk hlk hs
    rcases (hT l).1 hl with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
      rcases (hT k).1 hk with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
      obtain ⟨rfl, h⟩ := share_vert hs (by omega) (by omega) (by omega) (by omega)
    · exact hlk rfl
    · omega
    · omega
    · exact hlk rfl
  · intro l hl N
    rcases (hT l).1 hl with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact linear_right o (by omega) (by omega) hn hj N
    · exact linear_left o (by omega) (by omega) hn hj N
  · have hhz (i t : ℕ) : ‖N (horz o i t)‖ ≤ 1 := h2 _ fun h ↦ by
      rcases (hT _).1 h with ⟨j, -, h⟩ | ⟨j, -, h⟩ <;> exact vert_ne_horz _ _ _ _ _ h.symm
    have hvt (a j : ℕ) (h : vert o a j ∈ T) : ‖N (vert o a j)‖ ≤ linkBound (8 * βv) := by
      refine (h1 _ h).trans_eq ?_
      rw [strength, ite_eq_left (show (vert o a j).dir = 2 from rfl)]
      ring_nf
    refine (abs_matLoop_le o (b := fun _ ↦ 1) (t := fun _ ↦ 1) (r := fun _ ↦ linkBound (8 * βv))
      (l := fun _ ↦ linkBound (8 * βv)) (fun i ↦ hhz _ _) (fun i ↦ hhz _ _)
      (fun j ↦ hvt _ _ ((hT _).2 (.inl ⟨j, j.isLt, rfl⟩)))
      (fun j ↦ hvt _ _ ((hT _).2 (.inr ⟨j, j.isLt, rfl⟩)))).trans_eq ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow]
    ring

private theorem prod_first (m : ℝ) (n : ℕ) :
    ∏ j : Fin n, (if 0 < j.val then m else 1) = m ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ n => rw [Fin.prod_univ_succ]; simp

private theorem prod_last (m : ℝ) (n : ℕ) :
    ∏ j : Fin n, (if j.val + 1 < n then m else 1) = m ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ n => rw [Fin.prod_univ_castSucc]; simp

/-- **Perimeter bound.** Every link of the loop is averaged except one per corner, so
`2 n - 2` vertical links contribute `m(8 βv)` and `2 R - 2` horizontal links contribute
`m(4 βh + 4 βv)`. We assume that the box leaves two sites outside the loop in both directions.
Neither this bound nor `two_rail_bound` dominates, since two vertical links are given up here. -/
theorem perimeter_bound {βh βv : ℝ} (hh : 0 ≤ βh) (hv : 0 ≤ βv) (o : FinLatticeSites 3 L) {R : ℕ}
    (hr : 2 ≤ R) (hn0 : 2 ≤ n) (hR : R + 2 ≤ L) (hn : n + 2 ≤ L) :
    |∫ H, loop o R n H ∂gaugeLaw L βh βv| ≤
      linkBound (8 * βv) ^ (2 * n - 2) * linkBound (4 * βh + 4 * βv) ^ (2 * R - 2) := by
  classical
  let P : LatticeLink 3 L → Prop := fun l ↦
    ((∃ j, 0 < j ∧ j < n ∧ l = vert o R j) ∨ ∃ j, j + 1 < n ∧ l = vert o 0 j) ∨
      (∃ i, 0 < i ∧ i < R ∧ l = horz o i 0) ∨ ∃ i, i + 1 < R ∧ l = horz o i n
  let T : Finset (LatticeLink 3 L) := Finset.univ.filter P
  have hT (l) : l ∈ T ↔ P l := by simp [T]
  have hmv := (linkBound_lt_one (show 0 ≤ 8 * βv by positivity)).le
  have hmh := (linkBound_lt_one (show 0 ≤ 4 * βh + 4 * βv by positivity)).le
  refine loop_le_of_selected (by omega) βh hv o R n T (fun l _ ↦ .inl hh) ?_ ?_ fun N h1 h2 ↦ ?_
  · intro l hl k hk hlk hs
    have mixed {l k : LatticeLink 3 L}
        (hl : (∃ j, 0 < j ∧ j < n ∧ l = vert o R j) ∨ ∃ j, j + 1 < n ∧ l = vert o 0 j)
        (hk : (∃ i, 0 < i ∧ i < R ∧ k = horz o i 0) ∨ ∃ i, i + 1 < R ∧ k = horz o i n)
        (hs : Share l k) : False := by
      rcases hl with ⟨j, hj0, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
        rcases hk with ⟨i, hi0, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
        have := share_vert_horz hs (by omega) (by omega) (by omega) (by omega) <;> omega
    rcases (hT l).1 hl with hl | hl <;> rcases (hT k).1 hk with hk | hk
    · rcases hl with ⟨i, hi0, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
        rcases hk with ⟨j, hj0, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
        obtain ⟨rfl, h⟩ := share_vert hs (by omega) (by omega) (by omega) (by omega)
      · exact hlk rfl
      · omega
      · omega
      · exact hlk rfl
    · exact mixed hl hk hs
    · exact mixed hk hl hs.symm
    · rcases hl with ⟨i, hi0, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
        rcases hk with ⟨j, hj0, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
        obtain ⟨rfl, h⟩ := share_horz hs (by omega) (by omega) (by omega) (by omega)
      · exact hlk rfl
      · omega
      · omega
      · exact hlk rfl
  · intro l hl N
    rcases (hT l).1 hl with (⟨j, -, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨i, -, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact linear_right o (by omega) (by omega) (by omega) hj N
    · exact linear_left o (by omega) (by omega) (by omega) (by omega) N
    · exact linear_bottom o (by omega) (by omega) (by omega) hi N
    · exact linear_top o (by omega) (by omega) (by omega) (by omega) N
  · have hvt {a j : ℕ} {q : Prop} [Decidable q] (h : q → P (vert o a j)) :
        ‖N (vert o a j)‖ ≤ if q then linkBound (8 * βv) else 1 := by
      have hs : 2 * strength βh βv (vert o a j) = 8 * βv := by
        rw [strength, ite_eq_left (show (vert o a j).dir = 2 from rfl)]
        ring
      have h3 := h1 (vert o a j)
      rw [hs] at h3
      split_ifs with hq
      · exact h3 ((hT _).2 (h hq))
      · by_cases hm : vert o a j ∈ T
        · exact (h3 hm).trans hmv
        · exact h2 _ hm
    have hhz {a j : ℕ} {q : Prop} [Decidable q] (h : q → P (horz o a j)) :
        ‖N (horz o a j)‖ ≤ if q then linkBound (4 * βh + 4 * βv) else 1 := by
      have hs : 2 * strength βh βv (horz o a j) = 4 * βh + 4 * βv := by
        rw [strength, ite_eq_right (show (horz o a j).dir ≠ 2 by simp [horz])]
        ring
      have h3 := h1 (horz o a j)
      rw [hs] at h3
      split_ifs with hq
      · exact h3 ((hT _).2 (h hq))
      · by_cases hm : horz o a j ∈ T
        · exact (h3 hm).trans hmh
        · exact h2 _ hm
    refine (abs_matLoop_le o
      (fun i ↦ hhz (q := 0 < i.val) fun h ↦ .inr (.inl ⟨_, h, i.isLt, rfl⟩))
      (fun i ↦ hhz (q := i.val + 1 < R) fun h ↦ .inr (.inr ⟨_, h, rfl⟩))
      (fun j ↦ hvt (q := 0 < j.val) fun h ↦ .inl (.inl ⟨_, h, j.isLt, rfl⟩))
      (fun j ↦ hvt (q := j.val + 1 < n) fun h ↦ .inl (.inr ⟨_, h, rfl⟩))).trans_eq ?_
    rw [prod_first, prod_first, prod_last, prod_last,
      show 2 * n - 2 = (n - 1) + (n - 1) by omega, show 2 * R - 2 = (R - 1) + (R - 1) by omega,
      pow_add, pow_add]
    ring

/-- The factor of both sides is strictly smaller than the factor `bias (16 βv) ^ n` of
`CoarseWilson.height_bound`, for `βv > 0` and height at least one. -/
theorem two_rail_factor_lt {βv : ℝ} (hv : 0 < βv) {n : ℕ} (hn : n ≠ 0) :
    linkBound (8 * βv) ^ (2 * n) < bias (16 * βv) ^ n :=
  (pow_le_pow_of_le_one (linkBound_nonneg (by positivity)) (linkBound_lt_one (by positivity)).le
    (by omega)).trans_lt (linkBound_pow_lt_bias_pow hv hn)

/-- Two concrete loops in the periodic box with four sites per direction, at `βh = βv = 1`. Both
averages range over a genuine probability law. The perimeter bound for the `2 × 2` loop is the
product of four averaged links, and is below `0.51`. -/
example [Fintype (LatticeLink 3 4)] (o : FinLatticeSites 3 4) :
    |∫ H, loop o 2 4 H ∂gaugeLaw 4 1 1| ≤ linkBound 8 ^ 8 ∧
      |∫ H, loop o 2 2 H ∂gaugeLaw 4 1 1| < 0.51 := by
  have h1 := two_rail_bound (L := 4) (n := 4) 1 zero_le_one o (R := 2) le_rfl le_rfl le_rfl
  have h2 := perimeter_bound (L := 4) (n := 2) zero_le_one zero_le_one o (R := 2) le_rfl le_rfl
    le_rfl le_rfl
  norm_num at h1 h2
  refine ⟨h1, h2.trans_lt ?_⟩
  have hb := linkBound_le (show (0 : ℝ) ≤ 8 by norm_num)
  have h0 := linkBound_nonneg (show (0 : ℝ) ≤ 8 by norm_num)
  have h3 := pow_le_pow_left₀ h0 hb 2
  have h4 := mul_le_mul h3 h3 (by positivity) (by positivity)
  refine h4.trans_lt ?_
  norm_num

end Bounds

/-! ## Size of the loss factor -/

/-- **Explicit loss of one averaged link.** For `x ≥ 1` the loss `1 - m(x)` is at least
`(5 - √13) / (2 x)`. At `x = 1` this is an equality (`one_sub_linkBound_one`), so the constant
cannot be raised. The factor `tanh x` of a sign flip has the loss `2 / (exp (2 x) + 1)`. -/
theorem one_sub_linkBound_ge {x : ℝ} (hx : 1 ≤ x) : (5 - √13) / (2 * x) ≤ 1 - linkBound x := by
  have hx0 : 0 < x := by linarith
  have hs : 2 ≤ √13 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs2 : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h : √(9 + 4 * x ^ 2) ≤ 2 * x - 2 + √13 := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hs)]
  rw [linkBound, div_le_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  linarith

/-- The value at `x = 1`, where the constant in `one_sub_linkBound_ge` is attained. -/
theorem one_sub_linkBound_one : 1 - linkBound 1 = (5 - √13) / 2 := by
  rw [linkBound, show (9 : ℝ) + 4 * 1 ^ 2 = 13 by norm_num]
  ring

/-- The loss is at most `3 / (2 x)`, so the order `1 / x` in `one_sub_linkBound_ge` is exact. -/
theorem one_sub_linkBound_le {x : ℝ} (hx : 0 < x) : 1 - linkBound x ≤ 3 / (2 * x) := by
  have h : 2 * x ≤ √(9 + 4 * x ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [linkBound, le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  linarith

/-! ## The conditional area law with the larger rate -/

section Area

open CoarseWilson
open GaussianField (FinLatticeSites)

/-- The rate from both averaged sides, `2 (1 - m(8 βv)) / cutoff`. -/
def twoSidedRate (βv : ℝ) (s a w : ℕ) : ℝ := 2 * (1 - linkBound (8 * βv)) / cutoff s a w

private theorem cutoff_pos {s : ℕ} (hs : 0 < s) (a w : ℕ) : (0 : ℝ) < cutoff s a w := by
  unfold cutoff
  positivity

/-- **An explicit positive lower bound on the rate**, `6 / ((16 βv + 3) cutoff)`. -/
theorem twoSidedRate_ge {βv : ℝ} (hv : 0 ≤ βv) {s : ℕ} (hs : 0 < s) (a w : ℕ) :
    6 / ((16 * βv + 3) * cutoff s a w) ≤ twoSidedRate βv s a w := by
  have hc := cutoff_pos hs a w
  have h := linkBound_le (show 0 ≤ 8 * βv by positivity)
  have he : 6 / ((16 * βv + 3) * cutoff s a w) =
      2 * (1 - 2 * (8 * βv) / (2 * (8 * βv) + 3)) / cutoff s a w := by
    field_simp
    ring
  rw [he, twoSidedRate]
  gcongr

/-- The rate is strictly larger than `CoarseWilson.rate` at the same parameters. -/
theorem rate_lt_twoSidedRate {βv : ℝ} (hv : 0 ≤ βv) {s : ℕ} (hs : 0 < s) (a w : ℕ) :
    rate βv s a w < twoSidedRate βv s a w := by
  have hc := cutoff_pos hs a w
  have hm := linkBound_lt_one (show 0 ≤ 8 * βv by positivity)
  have hb := linkBound_pow_le_bias_pow hv 1
  rw [pow_one, pow_one] at hb
  refine (min_le_left _ _).trans_lt ?_
  rw [twoSidedRate]
  exact div_lt_div_of_pos_right (by linarith) hc

private theorem twoSidedRate_le_log {βv : ℝ} (hv : 0 ≤ βv) {s : ℕ} (hs : 0 < s) (a w : ℕ) :
    twoSidedRate βv s a w ≤ Real.log (4 / 3) / (4 * s) := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hm := linkBound_nonneg (show 0 ≤ 8 * βv by positivity)
  have hl : 1 / 4 ≤ Real.log (4 / 3) :=
    (by norm_num : (1 : ℝ) / 4 ≤ 1 - (4 / 3)⁻¹).trans
      (Real.one_sub_inv_le_log_of_pos (by norm_num))
  have hc : 32 * (s : ℝ) ≤ cutoff s a w := by
    unfold cutoff
    push_cast
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ s by positivity) (show (0 : ℝ) ≤ a + w by positivity)]
  calc
    _ ≤ 2 / (32 * (s : ℝ)) := by
      rw [twoSidedRate]
      exact div_le_div₀ (by norm_num) (by linarith) (by positivity) hc
    _ = 1 / 4 / (4 * s) := by field_simp; norm_num
    _ ≤ _ := div_le_div_of_nonneg_right hl (by positivity)

variable {L n : ℕ} [NeZero L] [Fintype (LatticeLink 3 L)]

/-- **Widths below the cutoff.** The loop mean decays in the area with the rate `twoSidedRate`. For
`R = 1` this uses one side and for `R ≥ 2` both sides. No transmission hypothesis is needed. -/
theorem small_width_two_sided (βh : ℝ) {βv : ℝ} (hv : 0 ≤ βv) (o : FinLatticeSites 3 L)
    {s R a w : ℕ} (hs : 0 < s) (hr : 0 < R) (hR : 2 * R ≤ L) (hn : n ≤ L)
    (h : R < cutoff s a w) :
    |∫ H, loop o R n H ∂gaugeLaw L βh βv| ≤ Real.exp (-twoSidedRate βv s a w * R * n) := by
  have hc := cutoff_pos hs a w
  have hx : 0 ≤ 8 * βv := by positivity
  have hm0 := linkBound_nonneg hx
  have hm1 := linkBound_lt_one hx
  have hρ : twoSidedRate βv s a w * cutoff s a w = 2 * (1 - linkBound (8 * βv)) :=
    div_mul_cancel₀ _ hc.ne'
  have hρ0 : 0 ≤ twoSidedRate βv s a w := div_nonneg (by linarith) hc.le
  have key {m : ℕ} (hle : twoSidedRate βv s a w * R * n ≤ m * (1 - linkBound (8 * βv))) :
      linkBound (8 * βv) ^ m ≤ Real.exp (-twoSidedRate βv s a w * R * n) := by
    refine (pow_le_pow_left₀ hm0 (by linarith [Real.add_one_le_exp (linkBound (8 * βv) - 1)] :
      linkBound (8 * βv) ≤ Real.exp (linkBound (8 * βv) - 1)) m).trans ?_
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (by linarith)
  rcases (show R = 1 ∨ 2 ≤ R by omega) with rfl | h2
  · refine (height_bound' βh hv o hr hR hn).trans (key ?_)
    have h32 : (2 : ℝ) ≤ cutoff s a w := by exact_mod_cast h
    have : twoSidedRate βv s a w ≤ 1 - linkBound (8 * βv) := by nlinarith
    rw [Nat.cast_one, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n)
  · refine (two_rail_bound βh hv o h2 (by omega) hn).trans (key ?_)
    have h3 : twoSidedRate βv s a w * R ≤ 2 * (1 - linkBound (8 * βv)) :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast h.le) hρ0).trans_eq hρ
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) n)]

/-- **Conditional finite area law with the larger rate.** The hypothesis `large` is the one of
`CoarseWilson.area_law`, and it is not proved here. Only the rate changes, from `rate` to
`twoSidedRate`, which is strictly larger (`rate_lt_twoSidedRate`). The improvement comes from widths
below the cutoff and is no evidence for the hypothesis. -/
theorem area_law_two_sided {W : Type*} [MeasurableSpace W] (βh : ℝ) {βv : ℝ} (hv : 0 ≤ βv)
    (o : FinLatticeSites 3 L) {s R a w : ℕ} (hs : 0 < s) (hr : 0 < R) (hR : 2 * R ≤ L)
    (hn : n ≤ L) (large : cutoff s a w ≤ R → Nonempty (Transmission W (gaugeLaw L βh βv)
      o R n (R / (2 * s) - w) a)) :
    |∫ H, loop o R n H ∂gaugeLaw L βh βv| ≤ Real.exp (-twoSidedRate βv s a w * R * n) := by
  rcases lt_or_ge R (cutoff s a w) with h | h
  · exact small_width_two_sided βh hv o hs hr hR hn h
  obtain ⟨t⟩ := large h
  have hs' : 0 < (s : ℝ) := by positivity
  have hd : a + w ≤ R / (2 * s) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    refine le_trans ?_ h
    unfold cutoff
    nlinarith
  refine (t.bound hR hn (by omega)).trans ?_
  have hq : R < (R / (2 * s) + 1) * (2 * s) :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 * s)).mp (by omega)
  have ht : (R : ℝ) < ((R / (2 * s) : ℕ) + 1 : ℝ) * (2 * s) := by exact_mod_cast hq
  have hu : R / (2 * s : ℝ) < (R / (2 * s) : ℕ) + 1 := (div_lt_iff₀ (by positivity)).mpr ht
  have hl : R / (2 * s : ℝ) - (a + (w : ℝ)) ≤ ↑(R / (2 * s) - w + 1 - a : ℕ) := by
    have he : ((R / (2 * s) : ℕ) : ℝ) + 1 ≤ ↑(R / (2 * s) - w + 1 - a : ℕ) + a + (w : ℝ) := by
      exact_mod_cast (show R / (2 * s) + 1 ≤ R / (2 * s) - w + 1 - a + a + w by omega)
    linarith
  refine (AnnealedPathBound.tail_le_exp n hs' hl ?_).trans ?_
  · unfold cutoff at h
    exact_mod_cast h
  · refine Real.exp_le_exp.2 ?_
    have h1 := twoSidedRate_le_log hv hs a w
    gcongr

end Area

end SKEFTHawking.LatticeGauge.TwoSidedLink
