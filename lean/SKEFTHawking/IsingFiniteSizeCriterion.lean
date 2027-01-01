import SKEFTHawking.IsingPlusState
import SKEFTHawking.SimonLieb

/-!
# A finite-size criterion for the Ising model on `ℤᵈ`

The model is the zero-field Ising model of `IsingOrder`, with weight `exp (β s s')` for each bond
and `β ≥ 0`. For a finite set `S` that contains the origin, `phi β S` is the sum over the bonds from
`x ∈ S` to a site outside `S` of `tanh β` times the correlation of the spins at the origin and `x`
in `S` with free boundary. It is a function of finitely many spins.

* `mean_simon_lieb`: the Simon-Lieb inequality of `SimonLieb` in a finite region with plus spins
  outside, for a translate of `S`.
* `spontMag_eq_zero_of_phi_lt_one`: if `phi β S < 1` for one `S`, the spontaneous magnetisation is
  zero. So the Gibbs measure is unique (`existsUnique_of_phi_lt_one`).
* `plusState_two_point_le_phi_pow`, `freeCorr_le_phi_pow`, `exists_exp_decay`: then the correlations
  decay exponentially, in the plus state and with free boundary in every finite region.
* `summable_plusState_iff`, `summable_freeTwoPoint_iff`: the sum over `x` of the correlations of the
  origin and `x` is finite if and only if `phi β S < 1` for some `S`.
* `lt_criticalBeta_of_phi_lt_one`: for `d ≥ 2`, `phi β S < 1` implies that `β` is strictly below the
  critical value. So `phi β S ≥ 1` for all `S` at the critical value (`one_le_phi_criticalBeta`),
  and the sum of the correlations is infinite there (`not_summable_freeTwoPoint`).
* `lt_criticalBeta_of_tanh_sq`, `criticalBeta_two_gt`: the origin with its neighbours as `S` gives a
  lower bound on the critical value.

For every `β` below the critical value there is a set `S` with `phi β S < 1`. That is the other half
of the theorem of sharpness, proved in `IsingSharpness.exists_phi_lt_one_iff`. Nothing is proved
about the magnetisation at the critical value.

The quantity `phi` and the criterion in this form are from Duminil-Copin and Tassion (Commun. Math.
Phys. 343 (2016) 725). Finite-volume criteria of this kind go back to Simon (Commun. Math. Phys. 77
(1980) 111) and Lieb (Commun. Math. Phys. 77 (1980) 127). The proof here uses the inequality in
Lieb's form. The full sharpness of the phase transition of the Ising model is due to Aizenman,
Barsky and Fernández (J. Stat. Phys. 47 (1987) 343). No novelty is claimed.
-/

namespace SKEFTHawking.IsingFiniteSizeCriterion

open Finset hiding expect
open MeasureTheory IsingContour IsingOrder IsingCritical IsingPlusState
open ClassicalIsing (spin)
open Griffiths (spinProd energy expect)
open scoped symmDiff Topology BoundedContinuousFunction

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The free model in a finite region -/

/-- The bonds with both ends in `S`. -/
def innerBonds (S : Finset (ι → ℤ)) : Finset (Bond ι) :=
  (touching S).filter fun b => b.1 ∈ S ∧ shift b.1 b.2 1 ∈ S

/-- The bonds with exactly one end in `S`. -/
def cutBonds (S : Finset (ι → ℤ)) : Finset (Bond ι) :=
  (touching S).filter fun b => ¬(b.1 ∈ S ↔ shift b.1 b.2 1 ∈ S)

/-- The end in `S` of a bond with one end in `S`. -/
def inEnd (S : Finset (ι → ℤ)) (b : Bond ι) : ι → ℤ := if b.1 ∈ S then b.1 else shift b.1 b.2 1

/-- The end outside `S` of a bond with one end in `S`. -/
def outEnd (S : Finset (ι → ℤ)) (b : Bond ι) : ι → ℤ := if b.1 ∈ S then shift b.1 b.2 1 else b.1

/-- The mean of `f` in the Ising model in `S` with free boundary: only the bonds with both ends in
`S` count. Spins outside `S` are set to plus. They play no role if `f` uses only spins in `S`. -/
def freeMean (β : ℝ) (S : Finset (ι → ℤ)) (f : Config ι → ℝ) : ℝ :=
  (∑ ξ : S → Bool, Real.exp (β * ∑ b ∈ innerBonds S, spin (glue S ξ (fun _ => true) b.1) *
      spin (glue S ξ (fun _ => true) (shift b.1 b.2 1))) * f (glue S ξ fun _ => true)) /
    ∑ ξ : S → Bool, Real.exp (β * ∑ b ∈ innerBonds S, spin (glue S ξ (fun _ => true) b.1) *
      spin (glue S ξ (fun _ => true) (shift b.1 b.2 1)))

/-- The correlation of the spins at `x` and `y` in the region `S` with free boundary. -/
def freeCorr (β : ℝ) (S : Finset (ι → ℤ)) (x y : ι → ℤ) : ℝ :=
  freeMean β S fun τ => spin (τ x) * spin (τ y)

/-- **The finite-size quantity** of Duminil-Copin and Tassion: the sum over the bonds from a site
`x ∈ S` to a site outside `S` of `tanh β` times the correlation of the origin and `x` in `S` with
free boundary. It depends on finitely many spins. -/
def phi (β : ℝ) (S : Finset (ι → ℤ)) : ℝ :=
  ∑ b ∈ cutBonds S, Real.tanh β * freeCorr β S 0 (inEnd S b)

private theorem tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 hx) (Real.cosh_pos x).le

/-! ### Reduction to products of spins -/

/-- The sites of `B` that lie in `Λ`. -/
private def sub (Λ B : Finset (ι → ℤ)) : Finset Λ := B.subtype (· ∈ Λ)

omit [DecidableEq ι] in
private theorem sub_singleton {Λ : Finset (ι → ℤ)} {x : ι → ℤ} (hx : x ∈ Λ) :
    sub Λ {x} = {⟨x, hx⟩} := by
  ext y
  rw [sub, mem_subtype, mem_singleton, mem_singleton, Subtype.ext_iff]

omit [DecidableEq ι] in
private theorem prod_spin_glue (Λ B : Finset (ι → ℤ)) (ξ : Λ → Bool) :
    ∏ x ∈ B, spin (glue Λ ξ (fun _ => true) x) = spinProd (sub Λ B) ξ := by
  have h : spinProd (sub Λ B) ξ =
      ∏ x ∈ B.subtype (· ∈ Λ), spin (glue Λ ξ (fun _ => true) x.1) :=
    prod_congr rfl fun x _ => by rw [glue_mem _ _ x.2]
  rw [h, prod_subtype_eq_prod_filter (f := fun x => spin (glue Λ ξ (fun _ => true) x))]
  refine (prod_filter_of_ne fun x _ hx => ?_).symm
  by_contra hc
  exact hx (by rw [glue_notMem _ _ hc]; norm_num [spin])

omit [DecidableEq ι] in
private theorem spin_glue (Λ : Finset (ι → ℤ)) (ξ : Λ → Bool) (x : ι → ℤ) :
    spin (glue Λ ξ (fun _ => true) x) = spinProd (sub Λ {x}) ξ := by
  rw [← prod_spin_glue, prod_singleton]

/-- The ends of a bond that lie in `Λ`. -/
private def bondSet (Λ : Finset (ι → ℤ)) (b : Bond ι) : Finset Λ :=
  sub Λ {b.1} ∆ sub Λ {shift b.1 b.2 1}

private theorem mean_eq_expect (β : ℝ) (Λ : Finset (ι → ℤ)) (f : Config ι → ℝ) :
    mean β Λ f (fun _ => true) =
      expect (touching Λ) (bondSet Λ) (fun _ => β) fun ξ => f (glue Λ ξ fun _ => true) := by
  have h (ξ : Λ → Bool) : weight β Λ (glue Λ ξ fun _ => true) =
      Real.exp (energy (touching Λ) (bondSet Λ) (fun _ => β) ξ) := by
    rw [weight, bondSum, energy, mul_sum]
    refine congrArg _ (sum_congr rfl fun b _ => ?_)
    rw [spin_glue, spin_glue, Griffiths.spinProd_mul, bondSet]
  unfold mean partition expect
  simp only [h]

private theorem freeMean_eq_expect (β : ℝ) (S : Finset (ι → ℤ)) (f : Config ι → ℝ) :
    freeMean β S f =
      expect (innerBonds S) (bondSet S) (fun _ => β) fun ξ => f (glue S ξ fun _ => true) := by
  have h (ξ : S → Bool) : Real.exp (β * ∑ b ∈ innerBonds S,
      spin (glue S ξ (fun _ => true) b.1) * spin (glue S ξ (fun _ => true) (shift b.1 b.2 1))) =
      Real.exp (energy (innerBonds S) (bondSet S) (fun _ => β) ξ) := by
    rw [energy, mul_sum]
    refine congrArg _ (sum_congr rfl fun b _ => ?_)
    rw [spin_glue, spin_glue, Griffiths.spinProd_mul, bondSet]
  unfold freeMean expect
  simp only [h]

private theorem freeCorr_eq_expect (β : ℝ) (S : Finset (ι → ℤ)) (x y : ι → ℤ) :
    freeCorr β S x y = expect (innerBonds S) (bondSet S) (fun _ => β)
      (spinProd (sub S {x} ∆ sub S {y})) := by
  rw [freeCorr, freeMean_eq_expect]
  simp only [spin_glue, Griffiths.spinProd_mul]

/-- For `β ≥ 0` the correlations with free boundary are at least zero. -/
theorem freeCorr_nonneg {β : ℝ} (hβ : 0 ≤ β) (S : Finset (ι → ℤ)) (x y : ι → ℤ) :
    0 ≤ freeCorr β S x y := by
  rw [freeCorr_eq_expect]
  exact Griffiths.griffiths_first _ _ (fun _ _ => hβ) _

/-- For `β ≥ 0` the finite-size quantity is at least zero. -/
theorem phi_nonneg {β : ℝ} (hβ : 0 ≤ β) (S : Finset (ι → ℤ)) : 0 ≤ phi β S :=
  sum_nonneg fun _ _ => mul_nonneg (tanh_nonneg hβ) (freeCorr_nonneg hβ _ _ _)

/-! ### Translated regions -/

/-- The translation by `v` on bonds. -/
private def moveBond (v : ι → ℤ) : Bond ι ≃ Bond ι :=
  (Equiv.addRight v).prodCongr (Equiv.refl ι)

omit [Fintype ι] in
private theorem shift_add (x v : ι → ℤ) (i : ι) (n : ℤ) : shift (x + v) i n = shift x i n + v := by
  simp only [shift]
  abel

omit [Fintype ι] in
private theorem ne_shift (x : ι → ℤ) (i : ι) : x ≠ shift x i 1 := fun h => by
  have h1 := congrFun h i
  rw [shift_self] at h1
  omega

private theorem mem_bondSet_move {Λ : Finset (ι → ℤ)} {v : ι → ℤ} {b : Bond ι} {x : Λ} :
    x ∈ bondSet Λ (moveBond v b) ↔ x.1 = b.1 + v ∨ x.1 = shift b.1 b.2 1 + v := by
  change x ∈ sub Λ {b.1 + v} ∆ sub Λ {shift (b.1 + v) b.2 1} ↔ _
  have h := ne_shift b.1 b.2
  rw [shift_add, mem_symmDiff, sub, sub, mem_subtype, mem_subtype, mem_singleton, mem_singleton]
  constructor
  · tauto
  · rintro (h1 | h1)
    · exact Or.inl ⟨h1, fun h2 => h (add_right_cancel (h1.symm.trans h2))⟩
    · exact Or.inr ⟨h1, fun h2 => h (add_right_cancel (h2.symm.trans h1))⟩

private theorem move_mem_touching {S Λ : Finset (ι → ℤ)} {v : ι → ℤ} (h : ∀ u ∈ S, u + v ∈ Λ)
    {b : Bond ι} (hb : b ∈ touching S) : moveBond v b ∈ touching Λ := by
  rw [mem_touching] at hb ⊢
  change b.1 + v ∈ Λ ∨ shift (b.1 + v) b.2 1 ∈ Λ
  rw [shift_add]
  exact hb.imp (h _) (h _)

/-- The correlations in `S` with free boundary, computed in a region that contains `S + v`. -/
private theorem freeCorr_eq_expect_move (β : ℝ) {S Λ : Finset (ι → ℤ)} {v : ι → ℤ}
    (h : ∀ u ∈ S, u + v ∈ Λ) {x y : ι → ℤ} (hx : x ∈ S) (hy : y ∈ S) :
    expect ((innerBonds S).map (moveBond v).toEmbedding) (bondSet Λ) (fun _ => β)
      (spinProd (sub Λ {x + v} ∆ sub Λ {y + v})) = freeCorr β S x y := by
  let e : S ↪ Λ := ⟨fun u => ⟨u.1 + v, h u.1 u.2⟩, fun u w huw =>
    Subtype.ext (add_right_cancel (congrArg Subtype.val huw))⟩
  have he (z : Λ) (T : Finset S) : z ∈ T.map e ↔ ∃ u ∈ T, u.1 + v = z.1 := by
    simp only [mem_map, Subtype.ext_iff]
    rfl
  have hsite {p q : ι → ℤ} (hp : p ∈ S) (hq : q ∈ S) :
      sub Λ {p + v} ∆ sub Λ {q + v} = (sub S {p} ∆ sub S {q}).map e := by
    rw [sub_singleton (h p hp), sub_singleton (h q hq), sub_singleton hp, sub_singleton hq]
    ext z
    simp only [he, mem_symmDiff, mem_singleton, Subtype.ext_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨p, hp⟩, Or.inl ⟨rfl, fun h3 => h2 (h1.trans (congrArg (· + v) h3))⟩, h1.symm⟩
      · exact ⟨⟨q, hq⟩, Or.inr ⟨rfl, fun h3 => h2 (h1.trans (congrArg (· + v) h3))⟩, h1.symm⟩
    · rintro ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩, h3⟩
      · exact Or.inl ⟨by rw [← h3, h1], fun h4 => h2 (add_right_cancel (h3.trans h4))⟩
      · exact Or.inr ⟨by rw [← h3, h1], fun h4 => h2 (add_right_cancel (h3.trans h4))⟩
  have hen (σ : Λ → Bool) : energy ((innerBonds S).map (moveBond v).toEmbedding) (bondSet Λ)
      (fun _ => β) σ = energy (innerBonds S) (fun b => (bondSet S b).map e) (fun _ => β) σ := by
    rw [energy, energy, sum_map]
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hb
    have h3 : bondSet Λ (moveBond v b) = (bondSet S b).map e := by
      rw [bondSet, bondSet, ← hsite h1 h2, ← shift_add]
      rfl
    rw [Equiv.coe_toEmbedding, h3]
  rw [freeCorr_eq_expect, ← SimonLieb.expect_map e, hsite hx hy]
  simp only [expect, hen]

/-! ### The Simon-Lieb inequality on the lattice -/

/-- **The Simon-Lieb inequality on `ℤᵈ`, with plus spins outside `Λ`.** Let `β ≥ 0`, let the
translate `S + v` lie in `Λ`, let `a ∈ S`, and let `B` be a finite set of sites outside `S + v`. The
mean of the spin at `a + v` times the spins in `B` is at most the sum over the bonds `(x, y)` from
`x ∈ S` to `y ∉ S` of `tanh β`, times the correlation of `a` and `x` in `S` with free boundary,
times the mean of the spin at `y + v` times the spins in `B`. The set `B` may be empty. -/
theorem mean_simon_lieb {β : ℝ} (hβ : 0 ≤ β) {S Λ : Finset (ι → ℤ)} {v : ι → ℤ}
    (h : ∀ u ∈ S, u + v ∈ Λ) {a : ι → ℤ} (ha : a ∈ S) {B : Finset (ι → ℤ)}
    (hB : ∀ u ∈ S, u + v ∉ B) :
    mean β Λ (fun τ => spin (τ (a + v)) * ∏ z ∈ B, spin (τ z)) (fun _ => true) ≤
      ∑ b ∈ cutBonds S, Real.tanh β * freeCorr β S a (inEnd S b) *
        mean β Λ (fun τ => spin (τ (outEnd S b + v)) * ∏ z ∈ B, spin (τ z)) fun _ => true := by
  let T : Finset Λ := univ.filter fun x => x.1 - v ∈ S
  have hT (x : Λ) : x ∈ T ↔ x.1 - v ∈ S := by simp [T]
  have hmean (x : ι → ℤ) :
      mean β Λ (fun τ => spin (τ x) * ∏ z ∈ B, spin (τ z)) (fun _ => true) =
        expect (touching Λ) (bondSet Λ) (fun _ => β) (spinProd (sub Λ {x} ∆ sub Λ B)) := by
    rw [mean_eq_expect]
    refine congrArg _ (funext fun ξ => ?_)
    rw [spin_glue, prod_spin_glue, Griffiths.spinProd_mul]
  have hin {b : Bond ι} (h1 : b.1 ∈ S) (h2 : shift b.1 b.2 1 ∈ S) :
      bondSet Λ (moveBond v b) ⊆ T ∧ (bondSet Λ (moveBond v b)).card = 2 := by
    constructor
    · intro x hx
      rw [hT]
      rcases mem_bondSet_move.1 hx with h3 | h3 <;> rw [h3, add_sub_cancel_right] <;> assumption
    · refine card_eq_two.2 ⟨⟨_, h _ h1⟩, ⟨_, h _ h2⟩, fun h3 => ne_shift b.1 b.2
        (add_right_cancel (congrArg Subtype.val h3)), ?_⟩
      ext x
      rw [mem_bondSet_move, mem_insert, mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
  have hout {b : Bond ι} (h1 : b.1 ∉ S) (h2 : shift b.1 b.2 1 ∉ S) :
      bondSet Λ (moveBond v b) ∩ T = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨h3, h4⟩ := mem_inter.1 hx
    rw [hT] at h4
    rcases mem_bondSet_move.1 h3 with h5 | h5 <;> rw [h5, add_sub_cancel_right] at h4
    exacts [h1 h4, h2 h4]
  have hcut {b : Bond ι} (hb : ¬(b.1 ∈ S ↔ shift b.1 b.2 1 ∈ S)) :
      bondSet Λ (moveBond v b) ∩ T = sub Λ {inEnd S b + v} ∧
        bondSet Λ (moveBond v b) \ T = sub Λ {outEnd S b + v} ∧ inEnd S b ∈ S := by
    have key {p q : ι → ℤ} (hp : p ∈ S) (hq : q ∉ S) (D : Finset Λ)
        (hD : ∀ x, x ∈ D ↔ x.1 = p + v ∨ x.1 = q + v) :
        D ∩ T = sub Λ {p + v} ∧ D \ T = sub Λ {q + v} := by
      constructor <;> ext x
      · rw [mem_inter, hD, hT, sub, mem_subtype, mem_singleton]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact h1
          · rw [h1, add_sub_cancel_right] at h2
            exact absurd h2 hq
        · intro h1
          exact ⟨Or.inl h1, by rwa [h1, add_sub_cancel_right]⟩
      · rw [mem_sdiff, hD, hT, sub, mem_subtype, mem_singleton]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · rw [h1, add_sub_cancel_right] at h2
            exact absurd hp h2
          · exact h1
        · intro h1
          exact ⟨Or.inr h1, by rwa [h1, add_sub_cancel_right]⟩
    by_cases h1 : b.1 ∈ S
    · have h2 : shift b.1 b.2 1 ∉ S := fun h2 => hb (iff_of_true h1 h2)
      rw [inEnd, outEnd, ite_eq_left h1, ite_eq_left h1]
      have h3 := key h1 h2 _ fun x => mem_bondSet_move
      exact ⟨h3.1, h3.2, h1⟩
    · have h2 : shift b.1 b.2 1 ∈ S := by
        by_contra h2
        exact hb (iff_of_false h1 h2)
      rw [inEnd, outEnd, ite_eq_right h1, ite_eq_right h1]
      have h3 := key h2 h1 _ fun x => mem_bondSet_move.trans or_comm
      exact ⟨h3.1, h3.2, h2⟩
  have hcard {b : Bond ι} (hb : ¬(b.1 ∈ S ↔ shift b.1 b.2 1 ∈ S)) :
      (bondSet Λ (moveBond v b) ∩ T).card = 1 := by
    obtain ⟨h1, -, h2⟩ := hcut hb
    rw [h1, sub_singleton (h _ h2), card_singleton]
  have hS1 : SimonLieb.inner (touching Λ) (bondSet Λ) T =
      (innerBonds S).map (moveBond v).toEmbedding := by
    ext b
    obtain ⟨b, rfl⟩ := (moveBond v).surjective b
    rw [← Equiv.coe_toEmbedding, mem_map', Equiv.coe_toEmbedding, SimonLieb.inner, mem_filter,
      innerBonds, mem_filter]
    constructor
    · rintro ⟨-, h1, h2⟩
      have h3 : b.1 ∈ S ∧ shift b.1 b.2 1 ∈ S := by
        by_cases h4 : b.1 ∈ S ↔ shift b.1 b.2 1 ∈ S
        · by_cases h5 : b.1 ∈ S
          · exact ⟨h5, h4.1 h5⟩
          · have h6 := hout h5 (mt h4.2 h5)
            rw [inter_eq_left.2 h1] at h6
            rw [h6, card_empty] at h2
            omega
        · have h6 := hcard h4
          rw [inter_eq_left.2 h1] at h6
          omega
      exact ⟨mem_touching.2 (Or.inl h3.1), h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨move_mem_touching h h1, hin h2 h3⟩
  have hS2 : SimonLieb.cut (touching Λ) (bondSet Λ) T =
      (cutBonds S).map (moveBond v).toEmbedding := by
    ext b
    obtain ⟨b, rfl⟩ := (moveBond v).surjective b
    rw [← Equiv.coe_toEmbedding, mem_map', Equiv.coe_toEmbedding, SimonLieb.cut, mem_filter,
      cutBonds, mem_filter]
    constructor
    · rintro ⟨-, h1⟩
      have h3 : ¬(b.1 ∈ S ↔ shift b.1 b.2 1 ∈ S) := fun h4 => by
        by_cases h5 : b.1 ∈ S
        · have h6 := hin h5 (h4.1 h5)
          rw [inter_eq_left.2 h6.1, h6.2] at h1
          omega
        · rw [hout h5 (mt h4.2 h5), card_empty] at h1
          omega
      refine ⟨mem_touching.2 ?_, h3⟩
      by_contra h4
      rw [not_or] at h4
      exact h3 (iff_of_false h4.1 h4.2)
    · rintro ⟨h1, h2⟩
      exact ⟨move_mem_touching h h1, hcard h2⟩
  have key := SimonLieb.simon_lieb (touching Λ) (bondSet Λ) (J := fun _ => β) (fun _ _ => hβ)
    (S := T) (fun b _ => by
      obtain ⟨b, rfl⟩ := (moveBond v).surjective b
      by_cases h4 : b.1 ∈ S ↔ shift b.1 b.2 1 ∈ S
      · by_cases h5 : b.1 ∈ S
        · exact Or.inr (hin h5 (h4.1 h5))
        · exact Or.inl (by rw [hout h5 (mt h4.2 h5), card_empty]; omega)
      · exact Or.inl (hcard h4).le)
    (a := ⟨a + v, h a ha⟩) ((hT _).2 (by rwa [add_sub_cancel_right])) (B := sub Λ B)
    (disjoint_left.2 fun x hx hxT => hB _ ((hT x).1 hxT) (by
      rw [sub_add_cancel]
      exact mem_subtype.1 hx))
  rw [hmean, sub_singleton (h a ha)]
  refine key.trans_eq ?_
  rw [hS1, hS2, sum_map]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨h1, h2, h3⟩ := hcut (mem_filter.1 hb).2
  rw [Equiv.coe_toEmbedding, h1, h2, hmean, ← freeCorr_eq_expect_move β h ha h3,
    sub_singleton (h a ha)]

/-! ### Distances and bounds -/

/-- The largest absolute value of a coordinate of `x`. -/
def supNorm (x : ι → ℤ) : ℕ := univ.sup fun j => (x j).natAbs

/-- The cube of side `2 n + 1` is the ball of radius `n`. -/
theorem mem_cube_iff {n : ℕ} {x : ι → ℤ} : x ∈ cube ι n ↔ supNorm x ≤ n := by
  rw [cube, mem_Icc, supNorm, Finset.sup_le_iff, Pi.le_def, Pi.le_def, ← forall_and]
  simp only [mem_univ, true_imp_iff]
  exact forall_congr' fun _ => by omega

omit [DecidableEq ι] in
private theorem supNorm_add_le (x y : ι → ℤ) : supNorm (x + y) ≤ supNorm x + supNorm y :=
  Finset.sup_le fun _ hj => (Int.natAbs_add_le _ _).trans
    (add_le_add (le_sup (f := fun j => (x j).natAbs) hj) (le_sup (f := fun j => (y j).natAbs) hj))

private theorem supNorm_single_le (i : ι) (c : ℤ) : supNorm (Pi.single i c) ≤ c.natAbs :=
  Finset.sup_le fun j _ => by
    by_cases h : j = i
    · subst h
      rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      exact Nat.zero_le _

omit [DecidableEq ι] in
private theorem supNorm_zero : supNorm (0 : ι → ℤ) = 0 :=
  Nat.le_zero.1 (Finset.sup_le fun _ _ => le_rfl)

private theorem inEnd_mem {S : Finset (ι → ℤ)} {b : Bond ι} (hb : b ∈ cutBonds S) :
    inEnd S b ∈ S := by
  have h := (mem_filter.1 hb).2
  rw [inEnd]
  split_ifs with h1
  · exact h1
  · by_contra h2
    exact h (iff_of_false h1 h2)

private theorem outEnd_notMem {S : Finset (ι → ℤ)} {b : Bond ι} (hb : b ∈ cutBonds S) :
    outEnd S b ∉ S := by
  have h := (mem_filter.1 hb).2
  rw [outEnd]
  split_ifs with h1
  · exact fun h2 => h (iff_of_true h1 h2)
  · exact h1

private theorem supNorm_outEnd_le_inEnd (S : Finset (ι → ℤ)) (b : Bond ι) :
    supNorm (outEnd S b) ≤ supNorm (inEnd S b) + 1 := by
  rw [outEnd, inEnd]
  split_ifs with h
  · exact (supNorm_add_le _ _).trans (add_le_add_right (supNorm_single_le _ _) _)
  · have h2 : b.1 = shift b.1 b.2 1 + Pi.single b.2 (-1) := by
      change _ = shift (shift b.1 b.2 1) b.2 (-1)
      rw [shift_shift, add_neg_cancel, shift_zero]
    conv_lhs => rw [h2]
    exact (supNorm_add_le _ _).trans (add_le_add_right (supNorm_single_le _ _) _)

private theorem supNorm_outEnd_le {S : Finset (ι → ℤ)} {L : ℕ} (hS : S ⊆ cube ι L) {b : Bond ι}
    (hb : b ∈ cutBonds S) : supNorm (outEnd S b) ≤ L + 1 :=
  (supNorm_outEnd_le_inEnd S b).trans
    (Nat.add_le_add_right (mem_cube_iff.1 (hS (inEnd_mem hb))) 1)

private theorem mean_le_one (β : ℝ) (Λ : Finset (ι → ℤ)) {f : Config ι → ℝ} (hf : ∀ τ, f τ ≤ 1)
    (η : Config ι) : mean β Λ f η ≤ 1 := by
  rw [mean, div_le_one (partition_pos β Λ η)]
  exact sum_le_sum fun ξ _ => mul_le_of_le_one_right (weight_pos _ _ _).le (hf _)

private theorem spin_le_one (b : Bool) : spin b ≤ 1 :=
  (le_abs_self _).trans (ClassicalIsing.abs_spin b).le

private theorem spin_mul_le_one (b c : Bool) : spin b * spin c ≤ 1 := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul, ClassicalIsing.abs_spin, ClassicalIsing.abs_spin, one_mul]

private theorem sum_cutBonds_le {β : ℝ} (hβ : 0 ≤ β) {S : Finset (ι → ℤ)} {m : Bond ι → ℝ} {c : ℝ}
    (hm : ∀ b ∈ cutBonds S, m b ≤ c) :
    ∑ b ∈ cutBonds S, Real.tanh β * freeCorr β S 0 (inEnd S b) * m b ≤ phi β S * c := by
  rw [phi, sum_mul]
  exact sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hm b hb)
    (mul_nonneg (tanh_nonneg hβ) (freeCorr_nonneg hβ _ _ _))

private theorem boxMag_eq_mean (β : ℝ) (Λ : Finset (ι → ℤ)) (x : ι → ℤ) :
    boxMag β Λ x = mean β Λ (fun τ => spin (τ x)) fun _ => true :=
  integral_boxLaw β Λ _ _

/-! ### Decay -/

/-- **Decay of the magnetisation.** Let `β ≥ 0`, and let `S` contain the origin and lie in the cube
of radius `L`. If `Λ` contains the cube of radius `k (L + 1)` around `v`, the mean spin at `v` with
plus spins outside `Λ` is at most `phi β S ^ k`. -/
theorem boxMag_le_phi_pow {β : ℝ} (hβ : 0 ≤ β) {S : Finset (ι → ℤ)} (h0 : 0 ∈ S) {L : ℕ}
    (hS : S ⊆ cube ι L) (k : ℕ) {Λ : Finset (ι → ℤ)} {v : ι → ℤ}
    (hΛ : ∀ u ∈ cube ι (k * (L + 1)), u + v ∈ Λ) : boxMag β Λ v ≤ phi β S ^ k := by
  induction k generalizing v with
  | zero =>
    rw [pow_zero, boxMag_eq_mean]
    exact mean_le_one β Λ (fun τ => spin_le_one _) _
  | succ k ih =>
    have hk : (k + 1) * (L + 1) = k * (L + 1) + (L + 1) := by ring
    rw [hk] at hΛ
    have h1 : ∀ u ∈ S, u + v ∈ Λ := fun u hu => hΛ u (mem_cube_iff.2
      ((mem_cube_iff.1 (hS hu)).trans (by omega)))
    have h2 := mean_simon_lieb hβ h1 h0 (B := ∅) fun _ _ => notMem_empty _
    simp only [prod_empty, mul_one, zero_add, ← boxMag_eq_mean] at h2
    rw [pow_succ']
    refine h2.trans (sum_cutBonds_le hβ fun b hb => ih fun u hu => ?_)
    rw [← add_assoc]
    exact hΛ _ (mem_cube_iff.2 ((supNorm_add_le _ _).trans
      (add_le_add (mem_cube_iff.1 hu) (supNorm_outEnd_le hS hb))))

/-- **Decay of correlations in a finite region.** Let `β ≥ 0`, and let `S` contain the origin and
lie in the cube of radius `L`. If `Λ` contains the cube of radius `k (L + 1)` around `v`, and `z` is
at distance at least `k (L + 1)` from `v`, the mean of the product of the spins at `v` and `z` with
plus spins outside `Λ` is at most `phi β S ^ k`. -/
theorem mean_two_point_le_phi_pow {β : ℝ} (hβ : 0 ≤ β) {S : Finset (ι → ℤ)} (h0 : 0 ∈ S) {L : ℕ}
    (hS : S ⊆ cube ι L) (k : ℕ) {Λ : Finset (ι → ℤ)} {v z : ι → ℤ}
    (hΛ : ∀ u ∈ cube ι (k * (L + 1)), u + v ∈ Λ) (hz : k * (L + 1) ≤ supNorm (z - v)) :
    mean β Λ (fun τ => spin (τ v) * spin (τ z)) (fun _ => true) ≤ phi β S ^ k := by
  induction k generalizing v with
  | zero =>
    rw [pow_zero]
    exact mean_le_one β Λ (fun τ => spin_mul_le_one _ _) _
  | succ k ih =>
    have hk : (k + 1) * (L + 1) = k * (L + 1) + (L + 1) := by ring
    rw [hk] at hΛ hz
    have h1 : ∀ u ∈ S, u + v ∈ Λ := fun u hu => hΛ u (mem_cube_iff.2
      ((mem_cube_iff.1 (hS hu)).trans (by omega)))
    have h2 := mean_simon_lieb hβ h1 h0 (B := {z}) fun u hu huz => by
      have h3 := mem_cube_iff.1 (hS hu)
      rw [← mem_singleton.1 huz, add_sub_cancel_right] at hz
      omega
    simp only [prod_singleton, zero_add] at h2
    rw [pow_succ']
    refine h2.trans (sum_cutBonds_le hβ fun b hb => ih (fun u hu => ?_) ?_)
    · rw [← add_assoc]
      exact hΛ _ (mem_cube_iff.2 ((supNorm_add_le _ _).trans
        (add_le_add (mem_cube_iff.1 hu) (supNorm_outEnd_le hS hb))))
    · have h3 := supNorm_add_le (z - (outEnd S b + v)) (outEnd S b)
      rw [show z - (outEnd S b + v) + outEnd S b = z - v by abel] at h3
      have h4 := supNorm_outEnd_le hS hb
      omega

private theorem exists_radius (S : Finset (ι → ℤ)) : ∃ L, S ⊆ cube ι L :=
  (eventually_subset_cube S).exists

/-- **The finite-size criterion.** Let `β ≥ 0`. If `phi β S < 1` for one finite set `S` that
contains the origin, the spontaneous magnetisation is zero. The condition involves only
finitely many spins. -/
theorem spontMag_eq_zero_of_phi_lt_one {β : ℝ} (hβ : 0 ≤ β) {S : Finset (ι → ℤ)} (h0 : 0 ∈ S)
    (h : phi β S < 1) : spontMag ι β = 0 := by
  obtain ⟨L, hL⟩ := exists_radius S
  refine le_antisymm ?_ (spontMag_nonneg hβ)
  refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (phi_nonneg hβ S) h) fun k => ?_
  refine (ciInf_le ⟨0, ?_⟩ (k * (L + 1))).trans
    (boxMag_le_phi_pow hβ h0 hL k fun u hu => by rwa [add_zero])
  rintro _ ⟨n, rfl⟩
  exact boxMag_nonneg hβ _ _

/-- Under the finite-size criterion there is exactly one Gibbs measure. -/
theorem existsUnique_of_phi_lt_one {β : ℝ} (hβ : 0 ≤ β) {S : Finset (ι → ℤ)} (h0 : 0 ∈ S)
    (h : phi β S < 1) : ∃! μ : ProbabilityMeasure (Config ι),
      MarkovSemigroups.IsGibbsMeasure (isingSpec ι β) (μ : Measure (Config ι)) :=
  (existsUnique_iff_spontMag_eq_zero hβ).2 (spontMag_eq_zero_of_phi_lt_one hβ h0 h)

private theorem tendsto_mean_plus {β : ℝ} (hβ : 0 ≤ β) (x y : ι → ℤ) :
    Filter.Tendsto (fun n => mean β (cube ι n) (fun τ => spin (τ x) * spin (τ y)) fun _ => true)
      Filter.atTop (𝓝 (∫ τ, spin (τ x) * spin (τ y) ∂(plusState ι β : Measure (Config ι)))) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (tendsto_plusState hβ)
    (BoundedContinuousFunction.mkOfCompact
      ⟨fun τ => spin (τ x) * spin (τ y), (continuous_spin x).mul (continuous_spin y)⟩)).congr
        fun n => integral_boxLaw β (cube ι n) _ _

/-- **Decay of correlations in infinite volume.** Let `β ≥ 0`, and let `S` contain the origin and
lie in the cube of radius `L`. In the plus state the mean of the product of the spins at `x` and `y`
is at most `phi β S` to the power `⌊|y - x| / (L + 1)⌋`, where `|·|` is the largest coordinate. -/
theorem plusState_two_point_le_phi_pow {β : ℝ} (hβ : 0 ≤ β) {S : Finset (ι → ℤ)} (h0 : 0 ∈ S)
    {L : ℕ} (hS : S ⊆ cube ι L) (x y : ι → ℤ) :
    ∫ τ, spin (τ x) * spin (τ y) ∂(plusState ι β : Measure (Config ι)) ≤
      phi β S ^ (supNorm (y - x) / (L + 1)) := by
  refine le_of_tendsto (tendsto_mean_plus hβ x y) ?_
  filter_upwards [eventually_subset_cube ((cube ι (supNorm (y - x) / (L + 1) * (L + 1))).map
    (Equiv.addRight x).toEmbedding)] with n hn
  exact mean_two_point_le_phi_pow hβ h0 hS _ (fun u hu => hn (mem_map_of_mem _ hu))
    (Nat.div_mul_le_self _ _)

/-! ### Free and plus boundary -/

private theorem move_zero_subset {S Λ : Finset (ι → ℤ)} (h : S ⊆ Λ) :
    (innerBonds S).map (moveBond 0).toEmbedding ⊆ innerBonds Λ := fun b hb => by
  obtain ⟨c, hc, rfl⟩ := mem_map.1 hb
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hc
  have h4 : (moveBond 0).toEmbedding c = c := Prod.ext (add_zero c.1) rfl
  rw [h4, innerBonds, mem_filter, mem_touching]
  exact ⟨Or.inl (h h2), h h2, h h3⟩

/-- For `β ≥ 0` the correlations with free boundary do not decrease when the region grows. -/
theorem freeCorr_mono {β : ℝ} (hβ : 0 ≤ β) {S Λ : Finset (ι → ℤ)} (h : S ⊆ Λ) {x y : ι → ℤ}
    (hx : x ∈ S) (hy : y ∈ S) : freeCorr β S x y ≤ freeCorr β Λ x y := by
  rw [← freeCorr_eq_expect_move β (v := 0) (fun u hu => by rw [add_zero]; exact h hu) hx hy,
    freeCorr_eq_expect, add_zero, add_zero]
  exact SimonLieb.expect_spinProd_mono_subset (move_zero_subset h) _ (fun _ _ => hβ) _

/-- For `β ≥ 0` a correlation with free boundary is at most the one with plus spins outside. -/
theorem freeCorr_le_mean {β : ℝ} (hβ : 0 ≤ β) (S : Finset (ι → ℤ)) (x y : ι → ℤ) :
    freeCorr β S x y ≤ mean β S (fun τ => spin (τ x) * spin (τ y)) fun _ => true := by
  rw [freeCorr_eq_expect, mean_eq_expect]
  simp only [spin_glue, Griffiths.spinProd_mul]
  exact SimonLieb.expect_spinProd_mono_subset (filter_subset _ _) _ (fun _ _ => hβ) _

/-- **Free correlations are below those of the plus state.** For `β ≥ 0` and sites `x` and `y` in a
finite region `S`, the correlation in `S` with free boundary is at most the two-point function of
the plus state. -/
theorem freeCorr_le_plusState {β : ℝ} (hβ : 0 ≤ β) {S : Finset (ι → ℤ)} {x y : ι → ℤ} (hx : x ∈ S)
    (hy : y ∈ S) : freeCorr β S x y ≤
      ∫ τ, spin (τ x) * spin (τ y) ∂(plusState ι β : Measure (Config ι)) := by
  refine ge_of_tendsto (tendsto_mean_plus hβ x y) ?_
  filter_upwards [eventually_subset_cube S] with n hn
  exact (freeCorr_mono hβ hn hx hy).trans (freeCorr_le_mean hβ _ x y)

/-- **Uniform decay with free boundary.** Let `β ≥ 0`, and let `S` contain the origin and lie in the
cube of radius `L`. For every finite region `Λ` and all `x` and `y` in `Λ`, the correlation with
free boundary is at most `phi β S` to the power `⌊|y - x| / (L + 1)⌋`. -/
theorem freeCorr_le_phi_pow {β : ℝ} (hβ : 0 ≤ β) {S : Finset (ι → ℤ)} (h0 : 0 ∈ S) {L : ℕ}
    (hS : S ⊆ cube ι L) {Λ : Finset (ι → ℤ)} {x y : ι → ℤ} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    freeCorr β Λ x y ≤ phi β S ^ (supNorm (y - x) / (L + 1)) :=
  (freeCorr_le_plusState hβ hx hy).trans (plusState_two_point_le_phi_pow hβ h0 hS x y)

/-- The two-point function of the infinite system with free boundary, between the origin and `x`:
the supremum over the cubes that contain `x`. For `β ≥ 0` the correlations increase with
the cube by `freeCorr_mono`, so this is the limit of large cubes. -/
def freeTwoPoint (β : ℝ) (x : ι → ℤ) : ℝ := ⨆ n, freeCorr β (cube ι (n + supNorm x)) 0 x

private theorem zero_mem_cube (n : ℕ) : (0 : ι → ℤ) ∈ cube ι n :=
  mem_cube_iff.2 (supNorm_zero.trans_le (Nat.zero_le n))

private theorem freeCorr_cube_le {β : ℝ} (hβ : 0 ≤ β) (x : ι → ℤ) (n : ℕ) :
    freeCorr β (cube ι (n + supNorm x)) 0 x ≤
      ∫ τ, spin (τ 0) * spin (τ x) ∂(plusState ι β : Measure (Config ι)) :=
  freeCorr_le_plusState hβ (zero_mem_cube _) (mem_cube_iff.2 (Nat.le_add_left _ _))

/-- For `β ≥ 0` the two-point function with free boundary is at most that of the plus state. -/
theorem freeTwoPoint_le_plusState {β : ℝ} (hβ : 0 ≤ β) (x : ι → ℤ) : freeTwoPoint β x ≤
    ∫ τ, spin (τ 0) * spin (τ x) ∂(plusState ι β : Measure (Config ι)) :=
  ciSup_le (freeCorr_cube_le hβ x)

private theorem freeCorr_le_freeTwoPoint {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} {x : ι → ℤ}
    (hx : x ∈ cube ι n) : freeCorr β (cube ι n) 0 x ≤ freeTwoPoint β x := by
  have h := le_ciSup (f := fun n => freeCorr β (cube ι (n + supNorm x)) 0 x)
    ⟨_, by rintro _ ⟨n, rfl⟩; exact freeCorr_cube_le hβ x n⟩ (n - supNorm x)
  simp only [Nat.sub_add_cancel (mem_cube_iff.1 hx)] at h
  exact h

/-- For `β ≥ 0` the two-point function with free boundary is at least zero. -/
theorem freeTwoPoint_nonneg {β : ℝ} (hβ : 0 ≤ β) (x : ι → ℤ) : 0 ≤ freeTwoPoint β x :=
  (freeCorr_nonneg hβ _ _ _).trans
    (freeCorr_le_freeTwoPoint hβ (mem_cube_iff.2 (le_refl (supNorm x))))

/-- For `β ≥ 0` the two-point function of the plus state is at least zero. -/
theorem plusState_two_point_nonneg {β : ℝ} (hβ : 0 ≤ β) (x : ι → ℤ) :
    0 ≤ ∫ τ, spin (τ 0) * spin (τ x) ∂(plusState ι β : Measure (Config ι)) :=
  (freeTwoPoint_nonneg hβ x).trans (freeTwoPoint_le_plusState hβ x)

/-! ### Summability -/

private theorem summable_prod {g : ℤ → ℝ} (h0 : ∀ n, 0 ≤ g n) (hg : Summable g) :
    Summable fun z : ι → ℤ => ∏ j, g (z j) := by
  refine summable_of_sum_le (c := ∏ _j : ι, ∑' n, g n)
    (fun z => prod_nonneg fun _ _ => h0 _) fun u => ?_
  obtain ⟨n, hn⟩ := exists_radius u
  calc ∑ z ∈ u, ∏ j, g (z j) ≤ ∑ z ∈ cube ι n, ∏ j, g (z j) :=
        sum_le_sum_of_subset_of_nonneg hn fun z _ _ => prod_nonneg fun _ _ => h0 _
    _ = ∏ _j : ι, ∑ m ∈ Icc (-(n : ℤ)) n, g m :=
        (prod_univ_sum (fun _ : ι => Icc (-(n : ℤ)) n) fun _ m => g m).symm
    _ ≤ _ := prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => h0 _) fun _ _ =>
        hg.sum_le_tsum _ fun _ _ => h0 _

omit [DecidableEq ι] in
private theorem exists_root {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {N : ℕ} (hN : N ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ρ ^ N = r :=
  ⟨r ^ ((N : ℝ)⁻¹), Real.rpow_pos_of_pos h0 _,
    Real.rpow_lt_one h0.le h1 (inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN))),
    Real.rpow_inv_natCast_pow h0.le hN⟩

/-- With `r = ρ ^ (M D)`, the power `r ^ ⌊n / M⌋` is at most `ρ ^ m / r` for `m ≤ D n`. -/
private theorem pow_div_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {M : ℕ} (hM : 0 < M) {D m n : ℕ}
    (hm : m ≤ D * n) : (ρ ^ (M * D)) ^ (n / M) ≤ (ρ ^ (M * D))⁻¹ * ρ ^ m := by
  have hp : 0 < ρ ^ (M * D) := pow_pos h0 _
  rw [le_inv_mul_iff₀ hp, ← pow_succ', ← pow_mul]
  refine pow_le_pow_of_le_one h0.le h1.le (hm.trans ?_)
  have h2 : n ≤ M * (n / M + 1) := (Nat.lt_mul_div_succ n hM).le
  calc D * n ≤ D * (M * (n / M + 1)) := Nat.mul_le_mul_left D h2
    _ = _ := by ring

private theorem summable_pow_supNorm {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {M : ℕ} (hM : 0 < M) :
    Summable fun z : ι → ℤ => r ^ (supNorm z / M) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_root h0 h1
    (N := M * (Fintype.card ι + 1)) (by positivity)
  have hg : Summable fun n : ℤ => ρ ^ n.natAbs := by
    have h2 := summable_geometric_of_lt_one hρ0.le hρ1
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa only [Int.natAbs_natCast] using h2
    · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using h2
  refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_)
    ((summable_prod (ι := ι) (fun n => by positivity) hg).mul_left r⁻¹)
  rw [prod_pow_eq_pow_sum, ← hρ]
  refine pow_div_le hρ0 hρ1 hM ?_
  calc ∑ j, (z j).natAbs ≤ ∑ _j : ι, supNorm z :=
        sum_le_sum fun j hj => le_sup (f := fun j => (z j).natAbs) hj
    _ = Fintype.card ι * supNorm z := by rw [sum_const, card_univ, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- **Exponential decay.** Let `β ≥ 0`. If `phi β S < 1` for one finite set `S` that contains the
origin, the two-point function of the plus state decays exponentially in the distance, with the same
constants for all pairs of sites. By `freeCorr_le_plusState` the same bound holds for free boundary
in every finite region. -/
theorem exists_exp_decay {β : ℝ} (hβ : 0 ≤ β) {S : Finset (ι → ℤ)} (h0 : 0 ∈ S)
    (h : phi β S < 1) : ∃ c > 0, ∃ C : ℝ, ∀ x y : ι → ℤ,
      ∫ τ, spin (τ x) * spin (τ y) ∂(plusState ι β : Measure (Config ι)) ≤
        C * Real.exp (-(c * supNorm (y - x))) := by
  obtain ⟨L, hL⟩ := exists_radius S
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_root (r := max (phi β S) (1 / 2))
    (lt_max_of_lt_right (by norm_num)) (max_lt h (by norm_num)) (N := (L + 1) * 1) (by omega)
  refine ⟨-Real.log ρ, neg_pos.2 (Real.log_neg hρ0 hρ1), (ρ ^ ((L + 1) * 1))⁻¹, fun x y => ?_⟩
  refine (plusState_two_point_le_phi_pow hβ h0 hL x y).trans ?_
  have h1 : Real.exp (-(-Real.log ρ * supNorm (y - x))) = ρ ^ supNorm (y - x) := by
    rw [neg_mul, neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log hρ0]
  rw [h1]
  refine (pow_le_pow_left₀ (phi_nonneg hβ S) (le_max_left _ (1 / 2)) _).trans ?_
  rw [← hρ]
  exact pow_div_le hρ0 hρ1 (Nat.succ_pos L) (by omega)

private theorem summable_of_phi_lt_one {β : ℝ} (hβ : 0 ≤ β) {S : Finset (ι → ℤ)} (h0 : 0 ∈ S)
    (h : phi β S < 1) :
    Summable fun x => ∫ τ, spin (τ 0) * spin (τ x) ∂(plusState ι β : Measure (Config ι)) := by
  obtain ⟨L, hL⟩ := exists_radius S
  refine Summable.of_nonneg_of_le (plusState_two_point_nonneg hβ) (fun x => ?_)
    (summable_pow_supNorm (r := max (phi β S) (1 / 2)) (lt_max_of_lt_right (by norm_num))
      (max_lt h (by norm_num)) (Nat.succ_pos L))
  have h1 := plusState_two_point_le_phi_pow hβ h0 hL 0 x
  rw [sub_zero] at h1
  exact h1.trans (pow_le_pow_left₀ (phi_nonneg hβ S) (le_max_left _ _) _)

/-- The finite-size quantity of a cube is at most `2 d` times a sum over the sites at distance `n`
from the origin. -/
private theorem phi_cube_le {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) {G : (ι → ℤ) → ℝ}
    (hG : ∀ x ∈ cube ι n, freeCorr β (cube ι n) 0 x ≤ G x) :
    phi β (cube ι n) ≤ 2 * Fintype.card ι * ∑ x ∈ (cube ι n).filter (supNorm · = n), G x := by
  classical
  let f : Bond ι → (ι → ℤ) × ι × Bool := fun b => (inEnd (cube ι n) b, b.2, decide (b.1 ∈ cube ι n))
  have hf : Function.Injective f := fun b c hbc => by
    obtain ⟨h1, h2, h3⟩ : inEnd (cube ι n) b = inEnd (cube ι n) c ∧ b.2 = c.2 ∧
        decide (b.1 ∈ cube ι n) = decide (c.1 ∈ cube ι n) := by
      simpa only [f, Prod.mk.injEq] using hbc
    have h4 : b.1 ∈ cube ι n ↔ c.1 ∈ cube ι n := decide_eq_decide.1 h3
    refine Prod.ext ?_ h2
    by_cases h5 : b.1 ∈ cube ι n
    · rwa [inEnd, inEnd, ite_eq_left h5, ite_eq_left (h4.1 h5)] at h1
    · rw [inEnd, inEnd, ite_eq_right h5, ite_eq_right (mt h4.2 h5), h2] at h1
      exact add_right_cancel h1
  have hmem {b : Bond ι} (hb : b ∈ cutBonds (cube ι n)) :
      inEnd (cube ι n) b ∈ (cube ι n).filter (supNorm · = n) := by
    have h1 := inEnd_mem hb
    refine mem_filter.2 ⟨h1, le_antisymm (mem_cube_iff.1 h1) ?_⟩
    have h2 := mt mem_cube_iff.2 (outEnd_notMem hb)
    have h3 := supNorm_outEnd_le_inEnd (cube ι n) b
    omega
  have ht : Real.tanh β ≤ 1 := (Real.tanh_lt_one β).le
  calc phi β (cube ι n) ≤ ∑ b ∈ cutBonds (cube ι n), G (inEnd (cube ι n) b) :=
        sum_le_sum fun b hb => (mul_le_of_le_one_left (freeCorr_nonneg hβ _ _ _) ht).trans
          (hG _ (inEnd_mem hb))
    _ = ∑ p ∈ (cutBonds (cube ι n)).image f, G p.1 :=
        (sum_image (f := fun p : (ι → ℤ) × ι × Bool => G p.1) fun _ _ _ _ h => hf h).symm
    _ ≤ ∑ p ∈ (cube ι n).filter (supNorm · = n) ×ˢ (univ : Finset (ι × Bool)), G p.1 := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p hp _ => ?_
        · obtain ⟨b, hb, rfl⟩ := mem_image.1 hp
          exact mem_product.2 ⟨hmem hb, mem_univ _⟩
        · have h1 := (mem_filter.1 (mem_product.1 hp).1).1
          exact (freeCorr_nonneg hβ _ _ _).trans (hG _ h1)
    _ = _ := by
        rw [sum_product, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        change ∑ _y : ι × Bool, G x = _
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
        push_cast
        ring

private theorem not_summable_of_one_le_phi {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ n, 1 ≤ phi β (cube ι n)) {G : (ι → ℤ) → ℝ}
    (hG : ∀ n, ∀ x ∈ cube ι n, freeCorr β (cube ι n) 0 x ≤ G x) : ¬Summable G := fun hs => by
  have hd : (0 : ℝ) < 2 * Fintype.card ι + 1 := by positivity
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hs _ (inv_pos.2 hd)
  obtain ⟨m, hm⟩ := exists_radius s
  have h1 := hs ((cube ι (m + 1)).filter (supNorm · = m + 1)) (disjoint_left.2 fun x hx hxs => by
    have h2 := (mem_filter.1 hx).2
    have h3 := mem_cube_iff.1 (hm hxs)
    omega)
  have h2 := (h (m + 1)).trans (phi_cube_le hβ (m + 1) (hG (m + 1)))
  have h3 := (le_abs_self _).trans_lt h1
  rw [← one_div, lt_div_iff₀ hd, mul_add, mul_one, mul_comm] at h3
  have h4 := mul_nonpos_of_nonneg_of_nonpos
    (show (0 : ℝ) ≤ 2 * Fintype.card ι by positivity) (by linarith :
      ∑ x ∈ (cube ι (m + 1)).filter (supNorm · = m + 1), G x ≤ 0)
  linarith

/-- **Summability of the two-point function.** For `β ≥ 0` the two-point function of the plus state,
without subtraction of the squared magnetisation, is summable over the lattice if and only if
`phi β S < 1` for some finite set `S` that contains the origin. -/
theorem summable_plusState_iff {β : ℝ} (hβ : 0 ≤ β) :
    (Summable fun x => ∫ τ, spin (τ 0) * spin (τ x) ∂(plusState ι β : Measure (Config ι))) ↔
      ∃ S : Finset (ι → ℤ), 0 ∈ S ∧ phi β S < 1 := by
  refine ⟨fun h => ?_, fun ⟨S, h0, h⟩ => summable_of_phi_lt_one hβ h0 h⟩
  by_contra hc
  push Not at hc
  exact not_summable_of_one_le_phi hβ (fun n => hc _ (zero_mem_cube n))
    (fun n x hx => freeCorr_le_plusState hβ (zero_mem_cube n) hx) h

/-- **Finite susceptibility with free boundary.** For `β ≥ 0` the two-point function with free
boundary is summable over the lattice if and only if `phi β S < 1` for some finite set `S` that
contains the origin. -/
theorem summable_freeTwoPoint_iff {β : ℝ} (hβ : 0 ≤ β) :
    Summable (freeTwoPoint (ι := ι) β) ↔ ∃ S : Finset (ι → ℤ), 0 ∈ S ∧ phi β S < 1 := by
  refine ⟨fun h => ?_, fun h => Summable.of_nonneg_of_le (freeTwoPoint_nonneg hβ)
    (freeTwoPoint_le_plusState hβ) ((summable_plusState_iff hβ).2 h)⟩
  by_contra hc
  push Not at hc
  exact not_summable_of_one_le_phi hβ (fun n => hc _ (zero_mem_cube n))
    (fun n x hx => freeCorr_le_freeTwoPoint hβ hx) h

/-! ### The critical value -/

/-- The finite-size quantity is a continuous function of `β`. -/
theorem continuous_phi (S : Finset (ι → ℤ)) : Continuous fun β => phi β S := by
  have ht : Continuous Real.tanh :=
    (Real.continuous_sinh.div Real.continuous_cosh fun _ => (Real.cosh_pos _).ne').congr
      fun x => (Real.tanh_eq_sinh_div_cosh x).symm
  refine continuous_finsetSum _ fun b _ => ht.mul ?_
  unfold freeCorr freeMean
  refine Continuous.div (continuous_finsetSum _ fun ξ _ => by fun_prop)
    (continuous_finsetSum _ fun ξ _ => by fun_prop) fun β => ?_
  exact (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'

/-- **The criterion is an open condition.** The set of `β` with `phi β S < 1` for some finite set
`S` that contains the origin is open. All real `β` are allowed; the negative ones are of no
interest. -/
theorem isOpen_phi_lt_one :
    IsOpen {β : ℝ | ∃ S : Finset (ι → ℤ), 0 ∈ S ∧ phi β S < 1} := by
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact isOpen_iUnion fun S => isOpen_const.inter (isOpen_lt (continuous_phi S) continuous_const)

/-- **The criterion gives lower bounds on the critical value.** Let `d ≥ 2` and `β ≥ 0`. If
`phi β S < 1` for one finite set `S` that contains the origin, then `β` is strictly below the
critical value. -/
theorem lt_criticalBeta_of_phi_lt_one [Nontrivial ι] {β : ℝ} (hβ : 0 ≤ β) {S : Finset (ι → ℤ)}
    (h0 : 0 ∈ S) (h : phi β S < 1) : β < criticalBeta ι := by
  obtain ⟨b, hb, hlt⟩ := ((((continuous_phi S).tendsto β).eventually_lt_const h).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : Set.Ioi β ∈ 𝓝[>] β)).exists
  refine (show β < b from hlt).trans_le (not_lt.1 fun hc => ?_)
  exact (spontMag_pos_of_criticalBeta_lt hc).ne'
    (spontMag_eq_zero_of_phi_lt_one (hβ.trans (le_of_lt hlt)) h0 hb)

/-- Where the spontaneous magnetisation is positive, `phi β S ≥ 1` for every finite set `S` that
contains the origin. -/
theorem one_le_phi_of_spontMag_pos {β : ℝ} (hβ : 0 ≤ β) (hm : 0 < spontMag ι β)
    {S : Finset (ι → ℤ)} (h0 : 0 ∈ S) : 1 ≤ phi β S :=
  not_lt.1 fun h => hm.ne' (spontMag_eq_zero_of_phi_lt_one hβ h0 h)

/-- **At the critical value** of the Ising model in dimension `d ≥ 2`, `phi β S ≥ 1` for every
finite set `S` that contains the origin. -/
theorem one_le_phi_criticalBeta [Nontrivial ι] {S : Finset (ι → ℤ)} (h0 : 0 ∈ S) :
    1 ≤ phi (criticalBeta ι) S :=
  not_lt.1 fun h => lt_irrefl _ (lt_criticalBeta_of_phi_lt_one
    (le_trans (by positivity) criticalBeta_mem_Icc.1) h0 h)

/-- **The susceptibility is infinite at the critical value.** For `d ≥ 2` and every `β` at or above
the critical value, the two-point function with free boundary is not summable over the lattice. -/
theorem not_summable_freeTwoPoint [Nontrivial ι] {β : ℝ} (h : criticalBeta ι ≤ β) :
    ¬Summable (freeTwoPoint (ι := ι) β) := fun hs => by
  have hβ : 0 ≤ β := (le_trans (by positivity) criticalBeta_mem_Icc.1).trans h
  obtain ⟨S, h0, h1⟩ := (summable_freeTwoPoint_iff hβ).1 hs
  exact h.not_gt (lt_criticalBeta_of_phi_lt_one hβ h0 h1)

/-- For `d ≥ 2` and every `β` at or above the critical value, the two-point function of the plus
state is not summable. The squared magnetisation is not subtracted, so above the critical value this
is not a statement about the susceptibility. -/
theorem not_summable_plusState [Nontrivial ι] {β : ℝ} (h : criticalBeta ι ≤ β) :
    ¬Summable fun x => ∫ τ, spin (τ 0) * spin (τ x) ∂(plusState ι β : Measure (Config ι)) :=
  fun hs => by
    have hβ : 0 ≤ β := (le_trans (by positivity) criticalBeta_mem_Icc.1).trans h
    obtain ⟨S, h0, h1⟩ := (summable_plusState_iff hβ).1 hs
    exact h.not_gt (lt_criticalBeta_of_phi_lt_one hβ h0 h1)

/-! ### Two small sets -/

private theorem freeCorr_self (β : ℝ) (S : Finset (ι → ℤ)) (x : ι → ℤ) : freeCorr β S x x = 1 := by
  rw [freeCorr_eq_expect, symmDiff_self]
  exact SimonLieb.expect_spinProd_empty _ _ _

/-- For `d ≥ 2` the finite-size quantity of the origin alone is `2 d tanh β`. -/
theorem phi_singleton [Nontrivial ι] (β : ℝ) :
    phi β ({0} : Finset (ι → ℤ)) = 2 * Fintype.card ι * Real.tanh β := by
  have h1 : cutBonds ({0} : Finset (ι → ℤ)) = touching {0} := by
    refine filter_true_of_mem fun b _ h => ?_
    have h2 := mem_touching.1 ‹b ∈ touching ({0} : Finset (ι → ℤ))›
    have h3 : b.1 ∈ ({0} : Finset (ι → ℤ)) ∧ shift b.1 b.2 1 ∈ ({0} : Finset (ι → ℤ)) :=
      h2.elim (fun h4 => ⟨h4, h.1 h4⟩) fun h4 => ⟨h.2 h4, h4⟩
    exact ne_shift b.1 b.2 ((mem_singleton.1 h3.1).trans (mem_singleton.1 h3.2).symm)
  have h2 : ∀ b ∈ cutBonds ({0} : Finset (ι → ℤ)),
      Real.tanh β * freeCorr β {0} 0 (inEnd {0} b) = Real.tanh β := fun b hb => by
    rw [mem_singleton.1 (inEnd_mem hb), freeCorr_self, mul_one]
  rw [phi, sum_congr rfl h2, h1, sum_const, (minEven_touching_singleton 0).2.2, nsmul_eq_mul]
  push_cast
  ring

/-- The neighbour of the origin in direction `p.1`, on the side given by `p.2`. -/
private def leaf (p : ι × Bool) : ι → ℤ := Pi.single p.1 (if p.2 then 1 else -1)

/-- The bond from the origin to `leaf p`. -/
private def leafBond (p : ι × Bool) : Bond ι := (if p.2 then 0 else Pi.single p.1 (-1), p.1)

/-- The origin and its `2 d` neighbours. -/
def starSet (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι → ℤ) :=
  insert 0 (univ.image (leaf (ι := ι)))

omit [Fintype ι] in
private theorem shift_eq_zero {x : ι → ℤ} {i : ι} (h : shift x i 1 = 0) :
    x = Pi.single i (-1) := by
  have h1 : shift (shift x i 1) i (-1) = x := by rw [shift_shift, add_neg_cancel, shift_zero]
  rw [← h1, h, shift, zero_add]

omit [Fintype ι] in
private theorem leafBond_ends (p : ι × Bool) :
    (leafBond p).1 = 0 ∧ shift (leafBond p).1 (leafBond p).2 1 = leaf p ∨
      (leafBond p).1 = leaf p ∧ shift (leafBond p).1 (leafBond p).2 1 = 0 := by
  obtain ⟨i, s⟩ := p
  cases s
  · refine Or.inr ⟨rfl, ?_⟩
    change shift (Pi.single i (-1)) i 1 = 0
    rw [shift, ← Pi.single_add, neg_add_cancel, Pi.single_zero]
  · exact Or.inl ⟨rfl, zero_add _⟩

omit [Fintype ι] in
/-- A bond with one end at the origin is a `leafBond`. -/
private theorem exists_leafBond {b : Bond ι} (h : b.1 = 0 ∨ shift b.1 b.2 1 = 0) :
    ∃ p, b = leafBond p := by
  rcases h with h | h
  · exact ⟨(b.2, true), Prod.ext h rfl⟩
  · exact ⟨(b.2, false), Prod.ext (shift_eq_zero h) rfl⟩

omit [Fintype ι] in
private theorem leaf_injective : Function.Injective (leaf (ι := ι)) := fun p q h => by
  obtain ⟨i, s⟩ := p
  obtain ⟨j, t⟩ := q
  have h1 := congrFun h i
  simp only [leaf, Pi.single_eq_same] at h1
  by_cases hij : i = j
  · subst hij
    rw [Pi.single_eq_same] at h1
    cases s <;> cases t <;> simp_all
  · rw [Pi.single_eq_of_ne hij] at h1
    cases s <;> simp_all

omit [Fintype ι] in
private theorem leaf_ne_zero (p : ι × Bool) : leaf p ≠ 0 := fun h => by
  have h1 := congrFun h p.1
  rw [leaf, Pi.single_eq_same] at h1
  obtain ⟨i, s⟩ := p
  cases s <;> simp_all

private theorem sum_leaf (p : ι × Bool) : ∑ j, leaf p j = if p.2 then 1 else -1 := by
  rw [leaf, sum_pi_single', ite_eq_left (mem_univ _)]

private theorem sum_shift (x : ι → ℤ) (i : ι) : ∑ j, shift x i 1 j = ∑ j, x j + 1 := by
  simp only [shift, Pi.add_apply, sum_add_distrib]
  rw [sum_pi_single', ite_eq_left (mem_univ _)]

private theorem mem_star {x : ι → ℤ} : x ∈ starSet ι ↔ x = 0 ∨ ∃ p, leaf p = x := by
  simp [starSet]

/-- The neighbours of the origin are not neighbours of each other. -/
private theorem star_bond {b : Bond ι} (h1 : b.1 ∈ starSet ι) (h2 : shift b.1 b.2 1 ∈ starSet ι) :
    b.1 = 0 ∨ shift b.1 b.2 1 = 0 := by
  rcases mem_star.1 h1 with h3 | ⟨p, hp⟩
  · exact Or.inl h3
  rcases mem_star.1 h2 with h4 | ⟨q, hq⟩
  · exact Or.inr h4
  have h5 := sum_shift b.1 b.2
  rw [← hq, ← hp, sum_leaf, sum_leaf] at h5
  split_ifs at h5 <;> omega

/-- In `starSet ι` the only bond at `leaf p` is the one to the origin. -/
private theorem eq_leafBond {b : Bond ι} {p : ι × Bool} (h1 : b.1 ∈ starSet ι)
    (h2 : shift b.1 b.2 1 ∈ starSet ι) (h : b.1 = leaf p ∨ shift b.1 b.2 1 = leaf p) :
    b = leafBond p := by
  obtain ⟨q, rfl⟩ := exists_leafBond (star_bond h1 h2)
  have hp := leaf_ne_zero p
  have h3 : leaf q = leaf p := by
    rcases leafBond_ends q with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h4, h3] at h
    · exact h.resolve_left hp.symm
    · exact h.resolve_right hp.symm
  rw [leaf_injective h3]

omit [Fintype ι] [DecidableEq ι] in
private theorem expect_le_one {V κ : Type*} [Fintype V] [DecidableEq V] (s : Finset κ)
    (C : κ → Finset V) (J : κ → ℝ) (A : Finset V) : expect s C J (spinProd A) ≤ 1 := by
  rw [expect, div_le_one (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)]
  refine sum_le_sum fun σ _ => mul_le_of_le_one_right (Real.exp_pos _).le ?_
  rcases Griffiths.spinProd_eq_or A σ with h | h <;> rw [h]
  norm_num

/-- If `x` has only one bond in `S`, its correlation with another site is at most `tanh β`. -/
private theorem freeCorr_le_tanh {β : ℝ} (hβ : 0 ≤ β) {S : Finset (ι → ℤ)} {x y : ι → ℤ}
    (hx : x ∈ S) (hxy : y ≠ x) {c : Bond ι}
    (hc : ∀ b ∈ innerBonds S, b.1 = x ∨ shift b.1 b.2 1 = x → b = c) :
    freeCorr β S y x ≤ Real.tanh β := by
  have key := SimonLieb.simon_lieb (innerBonds S) (bondSet S) (J := fun _ => β) (fun _ _ => hβ)
    (S := {⟨x, hx⟩}) (fun b _ => Or.inl ((card_le_card inter_subset_right).trans
      (card_singleton _).le)) (mem_singleton_self _) (B := sub S {y})
    (disjoint_singleton_right.2 fun h => hxy (mem_singleton.1 (mem_subtype.1 h)).symm)
  rw [freeCorr_eq_expect, symmDiff_comm, sub_singleton hx]
  refine key.trans ?_
  have hsub : SimonLieb.cut (innerBonds S) (bondSet S) {⟨x, hx⟩} ⊆ {c} := fun b hb => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hb
    obtain ⟨z, hz⟩ := card_pos.1 (h2.symm ▸ one_pos)
    obtain ⟨h3, h4⟩ := mem_inter.1 hz
    have h5 : moveBond 0 b = b := Prod.ext (add_zero b.1) rfl
    rw [← h5, mem_bondSet_move, mem_singleton.1 h4, add_zero, add_zero] at h3
    exact mem_singleton.2 (hc b h1 (h3.imp Eq.symm Eq.symm))
  have ht := tanh_nonneg hβ
  calc _ ≤ ∑ _b ∈ SimonLieb.cut (innerBonds S) (bondSet S) {⟨x, hx⟩}, Real.tanh β :=
        sum_le_sum fun b _ => mul_le_of_le_one_right (mul_nonneg ht
          (Griffiths.griffiths_first _ _ (fun _ _ => hβ) _)) (expect_le_one _ _ _ _) |>.trans
            (mul_le_of_le_one_right ht (expect_le_one _ _ _ _))
    _ ≤ ∑ _b ∈ ({c} : Finset (Bond ι)), Real.tanh β :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ht
    _ = _ := sum_singleton _ _

/-- **The origin and its neighbours.** For `d ≥ 2` and `β ≥ 0` the finite-size quantity of this set
is at most `2 d (2 d - 1) (tanh β)²`. Equality holds, which is not proved. -/
theorem phi_star_le [Nontrivial ι] {β : ℝ} (hβ : 0 ≤ β) :
    phi β (starSet ι) ≤ 2 * Fintype.card ι * (2 * Fintype.card ι - 1) * Real.tanh β ^ 2 := by
  have ht := tanh_nonneg hβ
  have hleaf (p : ι × Bool) : leaf p ∈ starSet ι := mem_star.2 (Or.inr ⟨p, rfl⟩)
  have h0 : (0 : ι → ℤ) ∈ starSet ι := mem_star.2 (Or.inl rfl)
  have hends (p : ι × Bool) : (leafBond p).1 ∈ starSet ι ∧
      shift (leafBond p).1 (leafBond p).2 1 ∈ starSet ι := by
    rcases leafBond_ends p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, h1]
    exacts [⟨h0, hleaf p⟩, ⟨hleaf p, h0⟩]
  have hcover {b : Bond ι} (hb : b ∈ cutBonds (starSet ι)) : ∃ p, inEnd (starSet ι) b = leaf p ∧
      b ∈ (touching {leaf p}).erase (leafBond p) := by
    have h1 := (mem_filter.1 hb).2
    have h2 : ¬(b.1 = 0 ∨ shift b.1 b.2 1 = 0) := fun h => by
      obtain ⟨p, rfl⟩ := exists_leafBond h
      exact h1 (iff_of_true (hends p).1 (hends p).2)
    have h3 : inEnd (starSet ι) b ≠ 0 := by
      rw [inEnd]
      split_ifs
      exacts [fun h => h2 (Or.inl h), fun h => h2 (Or.inr h)]
    obtain ⟨p, hp⟩ := (mem_star.1 (inEnd_mem hb)).resolve_left h3
    refine ⟨p, hp.symm, mem_erase.2 ⟨fun h => h1 ?_, mem_touching.2 ?_⟩⟩
    · rw [h]
      exact iff_of_true (hends p).1 (hends p).2
    · rw [hp, inEnd]
      split_ifs
      exacts [Or.inl (mem_singleton_self _), Or.inr (mem_singleton_self _)]
  have hcard (p : ι × Bool) :
      (((touching {leaf p}).erase (leafBond p)).card : ℝ) = 2 * Fintype.card ι - 1 := by
    have h1 : leafBond p ∈ touching {leaf p} := mem_touching.2 (by
      rcases leafBond_ends p with ⟨-, h2⟩ | ⟨h2, -⟩
      exacts [Or.inr (mem_singleton.2 h2), Or.inl (mem_singleton.2 h2)])
    have h2 := card_erase_add_one h1
    rw [(minEven_touching_singleton (leaf p)).2.2] at h2
    have h3 : (((touching {leaf p}).erase (leafBond p)).card : ℝ) + 1 = 2 * Fintype.card ι := by
      exact_mod_cast h2
    linarith
  calc phi β (starSet ι) ≤ ∑ _b ∈ cutBonds (starSet ι), Real.tanh β ^ 2 := by
        refine sum_le_sum fun b hb => ?_
        obtain ⟨p, hp, -⟩ := hcover hb
        rw [hp, pow_two]
        refine mul_le_mul_of_nonneg_left (freeCorr_le_tanh hβ (hleaf p) (leaf_ne_zero p).symm
          (c := leafBond p) fun c hc h => ?_) ht
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hc
        exact eq_leafBond h1 h2 h
    _ ≤ ∑ _b ∈ univ.biUnion fun p => (touching {leaf p}).erase (leafBond p), Real.tanh β ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (fun b hb => by
          obtain ⟨p, -, hp⟩ := hcover hb
          exact mem_biUnion.2 ⟨p, mem_univ _, hp⟩) fun _ _ _ => by positivity
    _ ≤ ∑ p : ι × Bool, ((touching {leaf p}).erase (leafBond p)).card * Real.tanh β ^ 2 := by
        rw [sum_const, nsmul_eq_mul, ← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_biUnion_le
    _ = _ := by
        simp only [hcard]
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
        push_cast
        ring

/-- **A lower bound on the critical value.** For `d ≥ 2` every `β ≥ 0` with
`2 d (2 d - 1) (tanh β)² < 1` is below the critical value. In dimension two this is `β < 0.297...`,
where the condition `d tanh (2 β) < 1` of `IsingCritical.lt_criticalBeta` gives `β < 0.274...`. -/
theorem lt_criticalBeta_of_tanh_sq [Nontrivial ι] {β : ℝ} (hβ : 0 ≤ β)
    (h : 2 * Fintype.card ι * (2 * Fintype.card ι - 1) * Real.tanh β ^ 2 < 1) :
    β < criticalBeta ι :=
  lt_criticalBeta_of_phi_lt_one hβ (mem_star.2 (Or.inl rfl)) ((phi_star_le hβ).trans_lt h)

/-- **A number.** In dimension two the critical value is larger than `0.288`. The exact value is
`log (1 + √2) / 2`, about `0.44`, which is not proved here. -/
theorem criticalBeta_two_gt : 288 / 1000 < criticalBeta (Fin 2) := by
  refine lt_criticalBeta_of_tanh_sq (by norm_num) ?_
  have h1 := tanh_nonneg (show (0 : ℝ) ≤ 288 / 1000 by norm_num)
  have h2 := ClassicalIsing.tanh_lt_self (show (0 : ℝ) < 288 / 1000 by norm_num)
  rw [Fintype.card_fin]
  push_cast
  nlinarith

end

end SKEFTHawking.IsingFiniteSizeCriterion
