/-
Two phases of the spin model of a family of CSS codes with bounded row weights.

Setting. `Q` is a CSS code on `n` positions: `HX * HZᵀ = 0`. The spins `σ` sit on the
rows of `HX`, every position `i` is an interaction term, the product of the spins on the
rows through `i`, and a vector `c` with `HZ c = 0` reverses the sign of the terms with
`c i = 1`. The partition function is
`spinSum HX β c = ∑_σ exp (β ∑_i ±1)`. Up to a factor that does not depend on `c` it is
`Z_c = cosetSum (rowSpace HX) x c = ∑ x^|v|`, `x = exp (-2β)`, over the vectors `v` in the
class of `c` modulo the rows of `HX` (`spinSum_eq`).

The quantity that separates the phases is `Z_c / Z_0 = exp (-F)`, with `F` the free energy cost
of the reversed signs. In the limit it is infinite in one window and zero in the other. Large `β`
is called low temperature, small `β` high temperature.

Results, with `shareBound n w d x = (n / (d (w - 1))) y^d / (1 - y)`, `y = (w - 1) x`.

* `outsideSum_le`: low temperature. If the rows of `HZ` have weight at most `w` and every
  nontrivial `v` has weight at least `d`, the nontrivial classes together have at most
  the share `shareBound n w d x` of the sum over all classes.
* `macWilliams`: `Z_c` is, up to a positive factor independent of `c`, the signed sum
  `∑ (-1)^(g·c) t^|g|` over `HX g = 0`, with `t = (1 - x) / (1 + x) = tanh β`.
* `CSSCode.classRatio_le`: `Z_c / Z_0 ≤ ε / (1 - ε)`, `ε = shareBound n w d x < 1`, for
  nontrivial `c`. `CSSCode.le_classRatio`, `CSSCode.classRatio_le_one`:
  `1 - 2 ε' ≤ Z_c / Z_0 ≤ 1` for every `c`, with `ε' = shareBound n w' d' (tanh β)` from
  the rows of `HX` and the dual distance `d'`.
* `CSSCode.tendsto_classRatio_zero`, `CSSCode.tendsto_classRatio_one`: the limits `0` and `1`
  at a fixed `β`, if `n y^d → 0` for the distance and the `y` of that side.
* `CSSCode.two_phases`, `CSSCode.two_phases_spin`: for a family with row weights at most
  `w`, `w'` and both distances growing faster than `log n`, the ratio tends to `0` for
  `(w - 1) exp (-2β) < 1` and to `1` for `0 ≤ β`, `(w' - 1) tanh β < 1`.
  `CSSCode.window_lt`: every `β` of the second window is below every `β` of the first.
  `CSSCode.two_le_sub_two_mul_sub_two`: so such a family has `2 ≤ (w - 2) (w' - 2)`.

Method. A nontrivial `v` contains a nontrivial minimal undetected set `K`, and removing it
divides the weight by `x^|K|`. At most `(w - 1)^(m - 1)` such sets of size `m` contain a
given position (`card_minUndetected_le`).

Limits. All statements concern finite sums and limits of their ratios. For a family as in
`CSSCode.two_phases` the two windows do not meet. Nothing is said about the values of `β` between
them, about one transition or its location, or about the free energy and its analyticity. Only
`ZMod 2` is treated.

Prior work. F. Wegner, J. Math. Phys. 12, 2259 (1971), for the models and the duality;
G. 't Hooft, Nucl. Phys. B 153, 141 (1979), for the ratios as a criterion; E. Dennis,
A. Kitaev, A. Landahl and J. Preskill, J. Math. Phys. 43, 4452 (2002), for the relation to
codes; Y. Jiang, I. Dumer, A. A. Kovalev and L. P. Pryadko, arXiv:1805.00644, for such
bounds in families of codes. The count of minimal sets is a contour argument as in R. Peierls
(1936) and R. Griffiths (1964), `macWilliams` is the identity of F. J. MacWilliams (1963), and
the exchange of `exp (-2β)` and `tanh β` goes back to H. A. Kramers and G. H. Wannier (1941).
No novelty is claimed.
-/

import SKEFTHawking.FaultTolerance.BoundedDegreeThreshold
import SKEFTHawking.FaultTolerance.MinimalUndetectedSets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace SKEFTHawking.FaultTolerance

open Finset Matrix Filter
open scoped Topology

variable {ι ρ ρ' : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The sums -/

open scoped Classical in
/-- The sum of `x^|v|` over all vectors `v` with zero syndrome. -/
noncomputable def kerSum (H : Matrix ρ ι (ZMod 2)) (x : ℝ) : ℝ :=
  ∑ v : ι → ZMod 2 with H *ᵥ v = 0, x ^ (binSupp v).card

open scoped Classical in
/-- The sum of `x^|v|` over the vectors `v` with zero syndrome outside `W`. -/
noncomputable def outsideSum (H : Matrix ρ ι (ZMod 2)) (W : Submodule (ZMod 2) (ι → ZMod 2))
    (x : ℝ) : ℝ :=
  ∑ v : ι → ZMod 2 with H *ᵥ v = 0 ∧ v ∉ W, x ^ (binSupp v).card

open scoped Classical in
/-- The sum of `x^|v|` over the class of `c` modulo `W`. -/
noncomputable def cosetSum (W : Submodule (ZMod 2) (ι → ZMod 2)) (x : ℝ) (c : ι → ZMod 2) : ℝ :=
  ∑ v : ι → ZMod 2 with v + c ∈ W, x ^ (binSupp v).card

/-- The bound `(n / (d (w - 1))) y^d / (1 - y)` with `y = (w - 1) x`. -/
noncomputable def shareBound (n w d : ℕ) (x : ℝ) : ℝ :=
  n / (d * ((w : ℝ) - 1)) * ((((w : ℝ) - 1) * x) ^ d / (1 - ((w : ℝ) - 1) * x))

omit [Fintype ι] [DecidableEq ι] in
private theorem add_self_vec (v : ι → ZMod 2) : v + v = 0 :=
  funext fun _ => CharTwo.add_self_eq_zero _

omit [DecidableEq ι] in
private theorem one_le_card_of_notMem {W : Submodule (ZMod 2) (ι → ZMod 2)} {v : ι → ZMod 2}
    (hv : v ∉ W) : 1 ≤ (binSupp v).card := by
  refine card_pos.2 (ne_empty_iff_nonempty.1 fun h => hv ?_)
  have h0 : v = 0 := funext fun i => by
    by_contra hi
    exact notMem_empty i (h ▸ mem_binSupp.2 hi)
  exact h0 ▸ W.zero_mem

/-- The class of `c` contains `c`, so its sum is positive. -/
theorem cosetSum_pos (W : Submodule (ZMod 2) (ι → ZMod 2)) {x : ℝ} (hx : 0 < x)
    (c : ι → ZMod 2) : 0 < cosetSum W x c := by
  classical
  refine sum_pos (fun _ _ => by positivity) ⟨c, ?_⟩
  simp [add_self_vec]

/-- The zero-syndrome vectors are those of `W` and those outside `W`. -/
theorem kerSum_eq_add {H : Matrix ρ ι (ZMod 2)} {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (hW : ∀ v ∈ W, H *ᵥ v = 0) (x : ℝ) : kerSum H x = cosetSum W x 0 + outsideSum H W x := by
  classical
  rw [kerSum, ← sum_filter_add_sum_filter_not _ (fun v => v ∈ W), filter_filter, filter_filter]
  congr 1
  refine sum_congr (filter_congr fun v _ => ?_) fun _ _ => rfl
  rw [add_zero]
  exact ⟨fun h => h.2, fun h => ⟨hW v h, h⟩⟩

/-- A nontrivial class lies outside `W`. -/
theorem cosetSum_le_outsideSum {H : Matrix ρ ι (ZMod 2)} {W : Submodule (ZMod 2) (ι → ZMod 2)}
    (hW : ∀ v ∈ W, H *ᵥ v = 0) {x : ℝ} (hx : 0 ≤ x) {c : ι → ZMod 2} (hc : H *ᵥ c = 0)
    (hcW : c ∉ W) : cosetSum W x c ≤ outsideSum H W x := by
  classical
  refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun _ _ _ => by positivity
  have h1 : v + c ∈ W := (mem_filter.1 hv).2
  have h2 : v = (v + c) + c := by rw [add_assoc, add_self_vec, add_zero]
  refine mem_filter.2 ⟨mem_univ _, ?_, fun h => hcW ?_⟩
  · rw [h2, mulVec_add, hW _ h1, hc, add_zero]
  · have := W.add_mem h h1
    rwa [← add_assoc, add_self_vec, zero_add] at this

/-! ### Low temperature: removing a minimal undetected set -/

/-- Adding the indicator of a part `K` of the support removes `K` from the support. -/
theorem card_binSupp_add_restr {v : ι → ZMod 2} {K : Finset ι} (h : K ⊆ binSupp v) :
    (binSupp v).card = K.card + (binSupp (v + restr K 1)).card := by
  have h1 : binSupp (v + restr K 1) = binSupp v \ K := by
    ext i
    rw [Finset.mem_sdiff, mem_binSupp, mem_binSupp, Pi.add_apply]
    by_cases hi : i ∈ K
    · have h2 := mem_binSupp.1 (h hi)
      simp only [restr, hi, ite_true, Pi.one_apply, not_true, and_false, iff_false]
      revert h2
      generalize v i = a
      revert a; decide
    · simp [restr, hi]
  rw [h1, add_comm, card_sdiff_add_card_eq_card h]

open scoped Classical in
/-- **Removing a minimal set.** The zero-syndrome vectors outside `W` have at most the
share `∑_K x^|K|` of the whole sum, with `K` running over the minimal undetected sets of
size at least `d`. -/
theorem outsideSum_le_sum_minUndetected {H : Matrix ρ ι (ZMod 2)}
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {d : ℕ}
    (hd : ∀ v : ι → ZMod 2, H *ᵥ v = 0 → v ∉ W → d ≤ (binSupp v).card) {x : ℝ} (hx : 0 ≤ x) :
    outsideSum H W x ≤
      (∑ K : Finset ι with MinUndetected H K ∧ d ≤ K.card, x ^ K.card) * kerSum H x := by
  set F := univ.filter fun K : Finset ι => MinUndetected H K ∧ d ≤ K.card with hF
  set S := univ.filter fun v : ι → ZMod 2 => H *ᵥ v = 0 ∧ v ∉ W with hS
  have h1 : outsideSum H W x ≤
      ∑ v ∈ S, ∑ K ∈ F, if K ⊆ binSupp v then x ^ (binSupp v).card else 0 := by
    refine sum_le_sum fun v hv => ?_
    obtain ⟨hv0, hvW⟩ := (mem_filter.1 hv).2
    obtain ⟨K, hKv, hK, hKW⟩ := exists_minUndetected_part hv0 hvW
    have hKF : K ∈ F := by
      refine mem_filter.2 ⟨mem_univ _, hK, ?_⟩
      have h0 : H *ᵥ restr K v = 0 := by rw [restr_eq_restr_one hKv]; exact hK.2.1
      exact binSupp_restr hKv ▸ hd _ h0 hKW
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun K =>
      if K ⊆ binSupp v then x ^ (binSupp v).card else 0) (fun K _ => ?_) hKF)
    · simp [hKv]
    · split_ifs <;> positivity
  refine h1.trans ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun K hK => ?_
  have hK0 : H *ᵥ restr K 1 = 0 := (mem_filter.1 hK).2.1.2.1
  rw [← sum_filter, kerSum, mul_sum]
  calc ∑ v ∈ S with K ⊆ binSupp v, x ^ (binSupp v).card
      = ∑ v ∈ S with K ⊆ binSupp v, x ^ K.card * x ^ (binSupp (v + restr K 1)).card :=
        sum_congr rfl fun v hv => by
          rw [card_binSupp_add_restr (mem_filter.1 hv).2, pow_add]
    _ = ∑ u ∈ (S.filter fun v => K ⊆ binSupp v).image (· + restr K 1),
          x ^ K.card * x ^ (binSupp u).card :=
        (sum_image (f := fun u : ι → ZMod 2 => x ^ K.card * x ^ (binSupp u).card)
          fun a _ b _ h => add_right_cancel h).symm
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun _ _ _ => by positivity
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
        have hv0 : H *ᵥ v = 0 := (mem_filter.1 (mem_filter.1 hv).1).2.1
        exact mem_filter.2 ⟨mem_univ _, by rw [mulVec_add, hv0, hK0, add_zero]⟩

open scoped Classical in
/-- **The sum over minimal undetected sets.** If the rows have weight at most `w ≥ 2` and
`y = (w - 1) x < 1`, the sum of `x^|K|` over the minimal undetected sets of size at least
`d ≥ 1` is at most `(n / (d (w - 1))) y^d / (1 - y)`. -/
theorem sum_minUndetected_le {H : Matrix ρ ι (ZMod 2)} {w d : ℕ} (hw : 2 ≤ w) (hd1 : 1 ≤ d)
    (hrow : ∀ r, (univ.filter fun i => H r i ≠ 0).card ≤ w) {x : ℝ} (hx : 0 ≤ x)
    (hy : ((w : ℝ) - 1) * x < 1) :
    ∑ K : Finset ι with MinUndetected H K ∧ d ≤ K.card, x ^ K.card ≤
      shareBound (Fintype.card ι) w d x := by
  have hw' : (0 : ℝ) < (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  set F := univ.filter fun K : Finset ι => MinUndetected H K ∧ d ≤ K.card with hF
  have hmaps : ∀ K ∈ F, K.card ∈ Ico d (Fintype.card ι + 1) := fun K hK =>
    mem_Ico.2 ⟨(mem_filter.1 hK).2.2, Nat.lt_succ_of_le (card_le_univ K)⟩
  have hcount : ∀ m ∈ Ico d (Fintype.card ι + 1),
      d * ((w : ℝ) - 1) * (F.filter fun K => K.card = m).card ≤
        Fintype.card ι * ((w : ℝ) - 1) ^ m := fun m hm => by
    have hdm : d ≤ m := (mem_Ico.1 hm).1
    have h := sum_card_le (B := F.filter fun K => K.card = m) (n := (w - 1) ^ (m - 1)) fun v =>
      card_minUndetected_le hrow v _ fun K hK =>
        ⟨(mem_filter.1 hK).2, (mem_filter.1 (mem_filter.1 hK).1).2,
          (mem_filter.1 (mem_filter.1 (mem_filter.1 hK).1).1).2.1⟩
    rw [sum_congr rfl fun K hK => (mem_filter.1 hK).2, sum_const, smul_eq_mul] at h
    have h1 : ((F.filter fun K => K.card = m).card : ℝ) * m ≤
        Fintype.card ι * ((w : ℝ) - 1) ^ (m - 1) := by
      have h2 : (((w - 1 : ℕ) : ℝ)) = (w : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [← h2]; exact_mod_cast h
    have h3 : (d : ℝ) ≤ m := by exact_mod_cast hdm
    calc d * ((w : ℝ) - 1) * ((F.filter fun K => K.card = m).card : ℝ)
        ≤ m * ((w : ℝ) - 1) * (F.filter fun K => K.card = m).card := by gcongr
      _ = ((w : ℝ) - 1) * ((F.filter fun K => K.card = m).card * m) := by ring
      _ ≤ ((w : ℝ) - 1) * (Fintype.card ι * ((w : ℝ) - 1) ^ (m - 1)) := by gcongr
      _ = Fintype.card ι * ((w : ℝ) - 1) ^ (m - 1 + 1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (hd1.trans hdm)]
  calc ∑ K ∈ F, x ^ K.card
      = ∑ m ∈ Ico d (Fintype.card ι + 1), ∑ K ∈ F with K.card = m, x ^ K.card :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ m ∈ Ico d (Fintype.card ι + 1), ((F.filter fun K => K.card = m).card : ℝ) * x ^ m :=
        sum_congr rfl fun m _ => by
          rw [sum_congr rfl fun K hK => by rw [(mem_filter.1 hK).2], sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ Ico d (Fintype.card ι + 1),
          Fintype.card ι / (d * ((w : ℝ) - 1)) * (((w : ℝ) - 1) * x) ^ m :=
        sum_le_sum fun m hm => by
          rw [mul_pow, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
          exact hcount m hm
    _ ≤ _ := by
        rw [← mul_sum, shareBound]
        exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by positivity) hy)
          (by positivity)

/-- The bound is nonnegative. -/
theorem shareBound_nonneg (n d : ℕ) {w : ℕ} (hw : 2 ≤ w) {x : ℝ} (hx : 0 ≤ x)
    (hy : ((w : ℝ) - 1) * x < 1) : 0 ≤ shareBound n w d x := by
  have hw' : (0 : ℝ) < (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  exact mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))

/-- **Low temperature: the share of the nontrivial vectors.** If the rows of `H` have weight at
most `w ≥ 2`, every zero-syndrome vector outside `W` has weight at least `d ≥ 1`, and
`y = (w - 1) x < 1`, then the zero-syndrome vectors outside `W` have at most the share
`(n / (d (w - 1))) y^d / (1 - y)` of the sum of `x^|v|` over all zero-syndrome vectors. -/
theorem outsideSum_le {H : Matrix ρ ι (ZMod 2)} {W : Submodule (ZMod 2) (ι → ZMod 2)} {w d : ℕ}
    (hw : 2 ≤ w) (hd1 : 1 ≤ d) (hrow : ∀ r, (univ.filter fun i => H r i ≠ 0).card ≤ w)
    (hd : ∀ v : ι → ZMod 2, H *ᵥ v = 0 → v ∉ W → d ≤ (binSupp v).card) {x : ℝ} (hx : 0 ≤ x)
    (hy : ((w : ℝ) - 1) * x < 1) :
    outsideSum H W x ≤ shareBound (Fintype.card ι) w d x * kerSum H x := by
  classical
  exact (outsideSum_le_sum_minUndetected hd hx).trans (mul_le_mul_of_nonneg_right
    (sum_minUndetected_le hw hd1 hrow hx hy) (sum_nonneg fun _ _ => by positivity))

/-! ### Fourier identity -/

/-- The sign `(-1)^a` of a binary number. -/
def bsign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

/-- The sign of `0` is `1`. -/
theorem bsign_zero : bsign 0 = 1 := by simp [bsign]

/-- The sign of `1` is `-1`. -/
theorem bsign_one : bsign 1 = -1 := by simp [bsign]

attribute [local simp] bsign_zero bsign_one

private theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- The sign is a character. -/
theorem bsign_add (a b : ZMod 2) : bsign (a + b) = bsign a * bsign b := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  obtain rfl | rfl := zmod_two_cases a <;> obtain rfl | rfl := zmod_two_cases b <;> simp [h]

private theorem bsign_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    bsign (∑ i ∈ s, f i) = ∏ i ∈ s, bsign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, bsign_add, ih]

open scoped Classical in
/-- The signed sum `∑ (-1)^(g·c) t^|g|` over the vectors `g` with `H g = 0`. -/
noncomputable def signedSum (H : Matrix ρ ι (ZMod 2)) (t : ℝ) (c : ι → ZMod 2) : ℝ :=
  ∑ g : ι → ZMod 2 with H *ᵥ g = 0, bsign (g ⬝ᵥ c) * t ^ (binSupp g).card

omit [DecidableEq ι] in
/-- A vector with zero syndrome is orthogonal to the row space. -/
theorem dotProduct_eq_zero_of_mem_rowSpace {H : Matrix ρ ι (ZMod 2)} {g u : ι → ZMod 2}
    (hg : H *ᵥ g = 0) (hu : u ∈ CSSCode.rowSpace H) : g ⬝ᵥ u = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    rw [dotProduct_comm]
    exact congrFun hg r
  | zero => exact dotProduct_zero _
  | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
  | smul k a _ ha => rw [dotProduct_smul, ha, smul_zero]

/-- A vector outside the row space is detected by some vector with zero syndrome. -/
theorem exists_dotProduct_ne_zero {H : Matrix ρ ι (ZMod 2)} {u : ι → ZMod 2}
    (hu : u ∉ CSSCode.rowSpace H) : ∃ g : ι → ZMod 2, H *ᵥ g = 0 ∧ g ⬝ᵥ u ≠ 0 := by
  obtain ⟨f, hfu, hf⟩ := Submodule.exists_le_ker_of_notMem hu
  have key : ∀ v : ι → ZMod 2, f v = v ⬝ᵥ fun i => f fun j => if i = j then 1 else 0 := fun v => by
    rw [LinearMap.pi_apply_eq_sum_univ f v]; rfl
  refine ⟨fun i => f fun j => if i = j then 1 else 0, funext fun r => ?_, ?_⟩
  · exact (key (H r)).symm.trans (hf (Submodule.subset_span ⟨r, rfl⟩))
  · rw [dotProduct_comm, ← key]; exact hfu

open scoped Classical in
/-- Orthogonality of characters on the zero-syndrome vectors. -/
private theorem sum_bsign_ker (H : Matrix ρ ι (ZMod 2)) (u : ι → ZMod 2) :
    ∑ g : ι → ZMod 2 with H *ᵥ g = 0, bsign (g ⬝ᵥ u) =
      if u ∈ CSSCode.rowSpace H then
        ((univ.filter fun g : ι → ZMod 2 => H *ᵥ g = 0).card : ℝ) else 0 := by
  split_ifs with hu
  · rw [sum_congr rfl fun g hg => by
      rw [dotProduct_eq_zero_of_mem_rowSpace (mem_filter.1 hg).2 hu, bsign_zero], sum_const,
      nsmul_eq_mul, mul_one]
  · obtain ⟨g₀, hg₀, hne⟩ := exists_dotProduct_ne_zero hu
    have h1 : g₀ ⬝ᵥ u = 1 := (zmod_two_cases _).resolve_left hne
    have h2 : ∑ g : ι → ZMod 2 with H *ᵥ g = 0, bsign (g ⬝ᵥ u) =
        ∑ g : ι → ZMod 2 with H *ᵥ g = 0, -bsign (g ⬝ᵥ u) := by
      refine sum_nbij' (· + g₀) (· + g₀) ?_ ?_ ?_ ?_ ?_
      · intro g hg
        simpa [mulVec_add, hg₀] using hg
      · intro g hg
        simpa [mulVec_add, hg₀] using hg
      · intro g _; rw [add_assoc, add_self_vec, add_zero]
      · intro g _; rw [add_assoc, add_self_vec, add_zero]
      · intro g _; rw [add_dotProduct, h1, bsign_add, bsign_one]; ring
    rw [sum_neg_distrib] at h2
    linarith

/-- The Fourier transform of `x^|v|` is `(1 + x)^n t^|g|` with `t = (1 - x) / (1 + x)`. -/
private theorem sum_pow_mul_bsign {x : ℝ} (hx : 1 + x ≠ 0) (g : ι → ZMod 2) :
    ∑ v : ι → ZMod 2, x ^ (binSupp v).card * bsign (g ⬝ᵥ v) =
      (1 + x) ^ Fintype.card ι * ((1 - x) / (1 + x)) ^ (binSupp g).card := by
  have hpow : ∀ (y : ℝ) (v : ι → ZMod 2),
      y ^ (binSupp v).card = ∏ i, if v i ≠ 0 then y else 1 := fun y v => by
    rw [← prod_filter, prod_const, binSupp]
  have h1 : ∀ v : ι → ZMod 2, x ^ (binSupp v).card * bsign (g ⬝ᵥ v) =
      ∏ i, ((if v i ≠ 0 then x else 1) * bsign (g i * v i)) := fun v => by
    rw [prod_mul_distrib, ← hpow, dotProduct, bsign_sum]
  have h2 := prod_univ_sum (fun _ : ι => (univ : Finset (ZMod 2)))
    fun i a => (if a ≠ 0 then x else 1) * bsign (g i * a)
  rw [Fintype.piFinset_univ] at h2
  rw [sum_congr rfl fun v _ => h1 v, ← h2, hpow, ← card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h3 : ∀ f : ZMod 2 → ℝ, ∑ a, f a = f 0 + f 1 := fun f => Fin.sum_univ_two f
  rw [h3]
  obtain h | h := zmod_two_cases (g i)
  · simp [h]
  · simp [h]; field_simp; ring

open scoped Classical in
/-- **Fourier identity (MacWilliams).** Up to the factor `(1 + x)^n / |ker H|`, which does not
depend on `c`, the sum of `x^|v|` over the class of `c` modulo the rows of `H` is the signed sum
over the vectors `g` with `H g = 0`, with `x` replaced by `(1 - x) / (1 + x)`. -/
theorem macWilliams (H : Matrix ρ ι (ZMod 2)) {x : ℝ} (hx : 1 + x ≠ 0) (c : ι → ZMod 2) :
    ((univ.filter fun g : ι → ZMod 2 => H *ᵥ g = 0).card : ℝ) *
        cosetSum (CSSCode.rowSpace H) x c =
      (1 + x) ^ Fintype.card ι * signedSum H ((1 - x) / (1 + x)) c := by
  have h1 : ((univ.filter fun g : ι → ZMod 2 => H *ᵥ g = 0).card : ℝ) *
      cosetSum (CSSCode.rowSpace H) x c = ∑ v : ι → ZMod 2, x ^ (binSupp v).card *
        ∑ g : ι → ZMod 2 with H *ᵥ g = 0, bsign (g ⬝ᵥ (v + c)) := by
    rw [cosetSum, mul_sum, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_bsign_ker]
    split_ifs <;> ring
  rw [h1, signedSum, mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  calc _ = bsign (g ⬝ᵥ c) * ∑ v : ι → ZMod 2, x ^ (binSupp v).card * bsign (g ⬝ᵥ v) := by
        rw [mul_sum]
        refine sum_congr rfl fun v _ => ?_
        rw [dotProduct_add, bsign_add]; ring
    _ = _ := by rw [sum_pow_mul_bsign hx]; ring

/-- `(1 - x) / (1 + x) = tanh β` for `x = exp (-2β)`. -/
theorem one_sub_div_one_add_exp (β : ℝ) :
    (1 - Real.exp (-2 * β)) / (1 + Real.exp (-2 * β)) = Real.tanh β := by
  have h1 : Real.exp (-2 * β) = Real.exp (-β) * Real.exp (-β) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp β * Real.exp (-β) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos β
  have h4 := Real.exp_pos (-β)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h1,
    div_div_div_cancel_right₀ two_ne_zero, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-2 * Real.exp (-β)) * h2

private theorem tanh_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ Real.tanh β := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 hβ) (Real.cosh_pos β).le

/-- For `t ≥ 0` the signed sum is at most the sum without signs, and the difference is at most
twice the part outside `W`, if `c` is orthogonal to `W`. -/
theorem signedSum_bounds (H : Matrix ρ ι (ZMod 2)) {W : Submodule (ZMod 2) (ι → ZMod 2)}
    {c : ι → ZMod 2} (hc : ∀ g ∈ W, g ⬝ᵥ c = 0) {t : ℝ} (ht : 0 ≤ t) :
    kerSum H t - 2 * outsideSum H W t ≤ signedSum H t c ∧ signedSum H t c ≤ kerSum H t := by
  classical
  have hs : ∀ a, -1 ≤ bsign a ∧ bsign a ≤ 1 := fun a => by
    obtain rfl | rfl := zmod_two_cases a <;> norm_num
  constructor
  · rw [kerSum, outsideSum, signedSum, ← filter_filter, sum_filter (fun g => g ∉ W), mul_sum,
      ← sum_sub_distrib]
    refine sum_le_sum fun g _ => ?_
    have h0 : 0 ≤ t ^ (binSupp g).card := by positivity
    by_cases hg : g ∈ W
    · simp [hg, hc g hg]
    · simp only [hg, not_false_eq_true, ite_true]
      nlinarith [(hs (g ⬝ᵥ c)).1]
  · exact sum_le_sum fun g _ => mul_le_of_le_one_left (by positivity) (hs _).2

/-- Without a twist the signed sum has no signs. -/
theorem signedSum_zero (H : Matrix ρ ι (ZMod 2)) (t : ℝ) : signedSum H t 0 = kerSum H t := by
  simp [signedSum, kerSum]

/-! ### The spin model -/

section Spin

variable [Fintype ρ] [DecidableEq ρ]

/-- The partition function of the spin model of `H`: spins `(-1)^(σ r)` on the rows, one term for
every position `i`, the product of the spins on the rows through `i`, with the sign reversed
where `c i = 1`. -/
noncomputable def spinSum (H : Matrix ρ ι (ZMod 2)) (β : ℝ) (c : ι → ZMod 2) : ℝ :=
  ∑ σ : ρ → ZMod 2, Real.exp (β * ∑ i, bsign ((σ ᵥ* H) i + c i))

omit [Fintype ι] [DecidableEq ι] [DecidableEq ρ] in
private theorem mem_rowSpace_iff {H : Matrix ρ ι (ZMod 2)} {u : ι → ZMod 2} :
    u ∈ CSSCode.rowSpace H ↔ ∃ σ : ρ → ZMod 2, σ ᵥ* H = u :=
  (Submodule.mem_span_range_iff_exists_fun (ZMod 2) (v := fun r => H r)).trans
    (exists_congr fun σ => by rw [vecMul_eq_sum])

omit [DecidableEq ι] in
private theorem exp_sum_bsign (β : ℝ) (v : ι → ZMod 2) :
    Real.exp (β * ∑ i, bsign (v i)) =
      Real.exp (β * Fintype.card ι) * Real.exp (-2 * β) ^ (binSupp v).card := by
  have h : ∑ i, bsign (v i) = Fintype.card ι - 2 * (binSupp v).card := by
    have h1 : ∀ i, bsign (v i) = 1 - 2 * if v i ≠ 0 then 1 else 0 := fun i => by
      by_cases hi : v i = 0 <;> simp [bsign, hi]; norm_num
    rw [sum_congr rfl fun i _ => h1 i, sum_sub_distrib, ← mul_sum, sum_boole, binSupp]
    simp
  rw [h, ← Real.exp_natCast_mul, ← Real.exp_add]
  congr 1; ring

open scoped Classical in
/-- **The spin model is the sum over a class.** With `x = exp (-2β)` and `N` the number of spin
configurations `σ` with `σ H = 0`, the partition function with the signs `c` is
`N exp (β n) ∑ x^|v|`, summed over the class of `c` modulo the rows of `H`: `v` is the set of
terms with value `-1`. -/
theorem spinSum_eq (H : Matrix ρ ι (ZMod 2)) (β : ℝ) (c : ι → ZMod 2) :
    spinSum H β c = (univ.filter fun σ : ρ → ZMod 2 => σ ᵥ* H = 0).card *
      Real.exp (β * Fintype.card ι) *
        cosetSum (CSSCode.rowSpace H) (Real.exp (-2 * β)) c := by
  set N := (univ.filter fun σ : ρ → ZMod 2 => σ ᵥ* H = 0).card with hN
  have hfib : ∀ v : ι → ZMod 2, (univ.filter fun σ : ρ → ZMod 2 => σ ᵥ* H + c = v).card =
      if v + c ∈ CSSCode.rowSpace H then N else 0 := fun v => by
    have h1 : ∀ σ : ρ → ZMod 2, σ ᵥ* H + c = v ↔ σ ᵥ* H = v + c := fun σ => by
      constructor
      · rintro rfl; rw [add_assoc, add_self_vec, add_zero]
      · intro h; rw [h, add_assoc, add_self_vec, add_zero]
    simp only [h1]
    split_ifs with hv
    · exact AddMonoidHom.card_fiber_eq_of_mem_range H.vecMulLinear (mem_rowSpace_iff.1 hv)
        ⟨0, map_zero _⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      exact fun σ _ h => hv (mem_rowSpace_iff.2 ⟨σ, h⟩)
  have h2 : spinSum H β c = ∑ σ : ρ → ZMod 2, Real.exp (β * Fintype.card ι) *
      Real.exp (-2 * β) ^ (binSupp (σ ᵥ* H + c)).card :=
    sum_congr rfl fun σ _ => exp_sum_bsign β (σ ᵥ* H + c)
  rw [h2, ← sum_fiberwise univ (fun σ : ρ → ZMod 2 => σ ᵥ* H + c), cosetSum, sum_filter, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2], sum_const, hfib, nsmul_eq_mul]
  split_ifs <;> simp; ring

/-- The ratio of two partition functions is the ratio of the sums over the classes. -/
theorem spinSum_div (H : Matrix ρ ι (ZMod 2)) (β : ℝ) (c : ι → ZMod 2) :
    spinSum H β c / spinSum H β 0 =
      cosetSum (CSSCode.rowSpace H) (Real.exp (-2 * β)) c /
        cosetSum (CSSCode.rowSpace H) (Real.exp (-2 * β)) 0 := by
  classical
  rw [spinSum_eq, spinSum_eq, mul_div_mul_left]
  have : 0 < (univ.filter fun σ : ρ → ZMod 2 => σ ᵥ* H = 0).card :=
    card_pos.2 ⟨0, by simp⟩
  positivity

end Spin

/-! ### Bounds for one code -/

namespace CSSCode

omit [DecidableEq ι] in
/-- The rows of `HX` have zero `HZ` syndrome. -/
private theorem HZ_mulVec_eq_zero (Q : CSSCode ρ ρ' ι) {v : ι → ZMod 2} (hv : v ∈ rowSpace Q.HX) :
    Q.HZ *ᵥ v = 0 := by
  funext r
  exact dotProduct_eq_zero_of_mem_rowSpace
    (funext fun s => congrFun (congrFun Q.orthogonal s) r) hv

/-- The ratio `Z_c / Z_0` at the coupling `β`, with `Z_c` the sum of `exp (-2β)^|v|` over the
class of `c` modulo the rows of `HX`. -/
noncomputable def classRatio (Q : CSSCode ρ ρ' ι) (β : ℝ) (c : ι → ZMod 2) : ℝ :=
  cosetSum (rowSpace Q.HX) (Real.exp (-2 * β)) c / cosetSum (rowSpace Q.HX) (Real.exp (-2 * β)) 0

/-- The ratio is positive. -/
theorem classRatio_pos (Q : CSSCode ρ ρ' ι) (β : ℝ) (c : ι → ZMod 2) : 0 < Q.classRatio β c :=
  div_pos (cosetSum_pos _ (Real.exp_pos _) _) (cosetSum_pos _ (Real.exp_pos _) _)

/-- The ratio is the ratio of the partition functions of the spin model of `HX`. -/
theorem spinSum_div_eq_classRatio [Fintype ρ] [DecidableEq ρ] (Q : CSSCode ρ ρ' ι) (β : ℝ)
    (c : ι → ZMod 2) :
    spinSum Q.HX β c / spinSum Q.HX β 0 = Q.classRatio β c :=
  spinSum_div _ _ _

/-- **Low temperature, one code.** Let the rows of `HZ` have weight at most `w ≥ 2`, let every
nontrivial vector with zero `HZ` syndrome have weight at least `d ≥ 1`, and let
`y = (w - 1) exp (-2β) < 1`. If `ε = (n / (d (w - 1))) y^d / (1 - y) < 1`, then all nontrivial
classes together have at most `ε / (1 - ε)` times the sum of the trivial class. -/
theorem outsideSum_div_le (Q : CSSCode ρ ρ' ι) {w d : ℕ} (hw : 2 ≤ w) (hd1 : 1 ≤ d)
    (hrow : ∀ r, (univ.filter fun i => Q.HZ r i ≠ 0).card ≤ w)
    (hd : ∀ v : ι → ZMod 2, Q.HZ *ᵥ v = 0 → v ∉ rowSpace Q.HX → d ≤ (binSupp v).card) {β : ℝ}
    (hy : ((w : ℝ) - 1) * Real.exp (-2 * β) < 1)
    (hε : shareBound (Fintype.card ι) w d (Real.exp (-2 * β)) < 1) :
    outsideSum Q.HZ (rowSpace Q.HX) (Real.exp (-2 * β)) /
        cosetSum (rowSpace Q.HX) (Real.exp (-2 * β)) 0 ≤
      shareBound (Fintype.card ι) w d (Real.exp (-2 * β)) /
        (1 - shareBound (Fintype.card ι) w d (Real.exp (-2 * β))) := by
  have h := outsideSum_le hw hd1 hrow hd (Real.exp_pos (-2 * β)).le hy
  rw [kerSum_eq_add (fun v hv => Q.HZ_mulVec_eq_zero hv)] at h
  rw [div_le_div_iff₀ (cosetSum_pos _ (Real.exp_pos _) _) (by linarith)]
  linarith

/-- **Low temperature, one class.** Under the hypotheses of `CSSCode.outsideSum_div_le`,
`Z_c / Z_0 ≤ ε / (1 - ε)` for every nontrivial class `c`. -/
theorem classRatio_le (Q : CSSCode ρ ρ' ι) {w d : ℕ} (hw : 2 ≤ w) (hd1 : 1 ≤ d)
    (hrow : ∀ r, (univ.filter fun i => Q.HZ r i ≠ 0).card ≤ w)
    (hd : ∀ v : ι → ZMod 2, Q.HZ *ᵥ v = 0 → v ∉ rowSpace Q.HX → d ≤ (binSupp v).card) {β : ℝ}
    (hy : ((w : ℝ) - 1) * Real.exp (-2 * β) < 1)
    (hε : shareBound (Fintype.card ι) w d (Real.exp (-2 * β)) < 1)
    {c : ι → ZMod 2} (hc : Q.HZ *ᵥ c = 0) (hcW : c ∉ rowSpace Q.HX) :
    Q.classRatio β c ≤ shareBound (Fintype.card ι) w d (Real.exp (-2 * β)) /
        (1 - shareBound (Fintype.card ι) w d (Real.exp (-2 * β))) :=
  (div_le_div_of_nonneg_right (cosetSum_le_outsideSum (fun _ hv => Q.HZ_mulVec_eq_zero hv)
    (Real.exp_pos _).le hc hcW) (cosetSum_pos _ (Real.exp_pos _) _).le).trans
    (Q.outsideSum_div_le hw hd1 hrow hd hy hε)

/-- The ratio is the ratio of the signed sums of the dual model at `tanh β`. -/
theorem classRatio_eq_signedSum_div (Q : CSSCode ρ ρ' ι) (β : ℝ) (c : ι → ZMod 2) :
    Q.classRatio β c = signedSum Q.HX (Real.tanh β) c / kerSum Q.HX (Real.tanh β) := by
  classical
  have hx : 1 + Real.exp (-2 * β) ≠ 0 := by positivity
  have h1 := macWilliams Q.HX hx c
  have h2 := macWilliams Q.HX hx 0
  rw [one_sub_div_one_add_exp] at h1 h2
  rw [signedSum_zero] at h2
  have hN : ((univ.filter fun g : ι → ZMod 2 => Q.HX *ᵥ g = 0).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_pos.2 ⟨0, by simp⟩).ne'
  rw [classRatio, ← mul_div_mul_left _ _ hN, h1, h2, mul_div_mul_left _ _ (pow_ne_zero _ hx)]

omit [DecidableEq ι] in
private theorem dot_eq_zero (Q : CSSCode ρ ρ' ι) {c : ι → ZMod 2} (hc : Q.HZ *ᵥ c = 0) :
    ∀ g ∈ rowSpace Q.HZ, g ⬝ᵥ c = 0 := fun g hg => by
  rw [dotProduct_comm]; exact dotProduct_eq_zero_of_mem_rowSpace hc hg

private theorem kerSum_pos (H : Matrix ρ ι (ZMod 2)) {t : ℝ} (ht : 0 ≤ t) : 0 < kerSum H t := by
  classical
  refine sum_pos' (fun _ _ => by positivity) ⟨0, by simp, ?_⟩
  simp [binSupp]

/-- For `β ≥ 0` no twist increases the partition function: `Z_c ≤ Z_0`. -/
theorem classRatio_le_one (Q : CSSCode ρ ρ' ι) {β : ℝ} (hβ : 0 ≤ β) (c : ι → ZMod 2) :
    Q.classRatio β c ≤ 1 := by
  have ht : 0 ≤ Real.tanh β := tanh_nonneg hβ
  rw [classRatio_eq_signedSum_div, div_le_one (kerSum_pos _ ht)]
  exact (signedSum_bounds Q.HX (W := ⊥) (fun g hg => by
    rw [(Submodule.mem_bot _).1 hg, zero_dotProduct]) ht).2

/-- **High temperature, one code.** Let the rows of `HX` have weight at most `w ≥ 2`, let every
nontrivial vector with zero `HX` syndrome have weight at least `d ≥ 1`, and let `β ≥ 0` with
`y = (w - 1) tanh β < 1`. Then `1 - 2 (n / (d (w - 1))) y^d / (1 - y) ≤ Z_c / Z_0` for every `c`
with `HZ c = 0`. -/
theorem le_classRatio (Q : CSSCode ρ ρ' ι) {w d : ℕ} (hw : 2 ≤ w) (hd1 : 1 ≤ d)
    (hrow : ∀ r, (univ.filter fun i => Q.HX r i ≠ 0).card ≤ w)
    (hd : ∀ v : ι → ZMod 2, Q.HX *ᵥ v = 0 → v ∉ rowSpace Q.HZ → d ≤ (binSupp v).card) {β : ℝ}
    (hβ : 0 ≤ β) (hy : ((w : ℝ) - 1) * Real.tanh β < 1)
    {c : ι → ZMod 2} (hc : Q.HZ *ᵥ c = 0) :
    1 - 2 * shareBound (Fintype.card ι) w d (Real.tanh β) ≤ Q.classRatio β c := by
  have ht : 0 ≤ Real.tanh β := tanh_nonneg hβ
  rw [classRatio_eq_signedSum_div, le_div_iff₀ (kerSum_pos _ ht)]
  have h1 := (signedSum_bounds Q.HX (Q.dot_eq_zero hc) ht).1
  have h2 := outsideSum_le hw hd1 hrow hd ht hy
  linarith

end CSSCode

/-! ### Families of codes -/

section Limit

variable {J : Type*} {l : Filter J}

/-- If `d / log n` tends to infinity, then `n y^d` tends to zero for every `0 ≤ y < 1`. -/
theorem tendsto_mul_pow_of_growth {n d : J → ℕ}
    (h : Tendsto (fun j => (d j : ℝ) / Real.log (n j)) l atTop) {y : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y < 1) : Tendsto (fun j => (n j : ℝ) * y ^ d j) l (𝓝 0) := by
  set z := max y (1 / 2) with hz
  have hz0 : 0 < z := lt_max_of_lt_right (by norm_num)
  have hz1 : z < 1 := max_lt hy1 (by norm_num)
  set a := -Real.log z with ha
  have ha0 : 0 < a := neg_pos.2 (Real.log_neg hz0 hz1)
  have hlim : Tendsto (fun j => Real.exp (-(Real.log 2 *
      (a * ((d j : ℝ) / Real.log (n j)) - 1)))) l (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_atTop_add_const_right l (-1) (h.const_mul_atTop ha0)).const_mul_atTop
        (Real.log_pos one_lt_two))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun j => by positivity) ?_
  filter_upwards [h.eventually_ge_atTop (1 / a), h.eventually_gt_atTop 0] with j hj hj0
  have hn : 2 ≤ n j := by
    by_contra hcon
    have : n j = 0 ∨ n j = 1 := by omega
    rcases this with h0 | h0 <;> simp [h0] at hj0
  have hn' : (2 : ℝ) ≤ n j := by exact_mod_cast hn
  have hlog : Real.log 2 ≤ Real.log (n j) := Real.log_le_log two_pos hn'
  have hlog0 : 0 < Real.log (n j) := (Real.log_pos one_lt_two).trans_le hlog
  have h1 : 0 ≤ a * ((d j : ℝ) / Real.log (n j)) - 1 := by
    rw [div_le_iff₀ ha0] at hj; linarith
  calc (n j : ℝ) * y ^ d j ≤ n j * z ^ d j := by gcongr; exact le_max_left _ _
    _ = Real.exp (Real.log (n j) - a * d j) := by
        rw [Real.exp_sub, Real.exp_log (by linarith), mul_comm a, ha, mul_neg, Real.exp_neg,
          Real.exp_natCast_mul, Real.exp_log hz0, div_inv_eq_mul]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have h2 := mul_le_mul_of_nonneg_right hlog h1
        have h3 : Real.log (n j) * (a * ((d j : ℝ) / Real.log (n j)) - 1) =
            a * d j - Real.log (n j) := by field_simp
        linarith

/-- The bound, with `max d 1` in place of `d`, tends to zero if `n y^d` does, where
`y = (w - 1) x < 1`. -/
theorem tendsto_shareBound {n d : J → ℕ} {w : ℕ} (hw : 2 ≤ w) {x : ℝ} (hx : 0 ≤ x)
    (hy : ((w : ℝ) - 1) * x < 1)
    (h : Tendsto (fun j => (n j : ℝ) * (((w : ℝ) - 1) * x) ^ d j) l (𝓝 0)) :
    Tendsto (fun j => shareBound (n j) w (max (d j) 1) x) l (𝓝 0) := by
  have hw' : (1 : ℝ) ≤ (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  have hlim := h.div_const (1 - ((w : ℝ) - 1) * x)
  rw [zero_div] at hlim
  refine squeeze_zero (fun j => shareBound_nonneg _ _ hw hx hy) (fun j => ?_) hlim
  have h1 : 0 < 1 - ((w : ℝ) - 1) * x := by linarith
  refine (div_max_mul_geom_le (Nat.cast_nonneg _) (by linarith) (by positivity) hy (d j)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (div_le_self (Nat.cast_nonneg _) hw') (by positivity)

end Limit

namespace CSSCode

section Family

variable {J : Type*} {l : Filter J} {ι ρ ρ' : J → Type*} [∀ j, Fintype (ι j)]
  [∀ j, DecidableEq (ι j)]

/-- **Low temperature, families.** At a fixed `β` with `y = (w - 1) exp (-2β) < 1`, the ratio tends
to `0` along every family of codes with `n y^d → 0` and every choice of nontrivial classes. Only the
rows of the `HZ` and the distance `d` enter. -/
theorem tendsto_classRatio_zero (Q : ∀ j, CSSCode (ρ j) (ρ' j) (ι j)) {w : ℕ} (hw : 2 ≤ w)
    (hrowZ : ∀ j r, (univ.filter fun i => (Q j).HZ r i ≠ 0).card ≤ w) {d : J → ℕ}
    (hd : ∀ j (v : ι j → ZMod 2), (Q j).HZ *ᵥ v = 0 → v ∉ rowSpace (Q j).HX →
      d j ≤ (binSupp v).card) {β : ℝ} (hy : ((w : ℝ) - 1) * Real.exp (-2 * β) < 1)
    (h : Tendsto (fun j => (Fintype.card (ι j) : ℝ) *
      (((w : ℝ) - 1) * Real.exp (-2 * β)) ^ d j) l (𝓝 0))
    {c : ∀ j, ι j → ZMod 2} (hc : ∀ j, (Q j).HZ *ᵥ c j = 0)
    (hcW : ∀ j, c j ∉ rowSpace (Q j).HX) :
    Tendsto (fun j => (Q j).classRatio β (c j)) l (𝓝 0) := by
  have hε := tendsto_shareBound hw (Real.exp_pos (-2 * β)).le hy h
  have hlim := hε.div (tendsto_const_nhds.sub hε) (by norm_num : (1 : ℝ) - 0 ≠ 0)
  rw [zero_div] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun j => ((Q j).classRatio_pos β (c j)).le) ?_
  filter_upwards [hε.eventually_lt_const one_pos] with j h2
  exact (Q j).classRatio_le hw (le_max_right _ _) (hrowZ j)
    (fun v hv hvW => max_le (hd j v hv hvW) (one_le_card_of_notMem hvW)) hy h2 (hc j) (hcW j)

/-- **High temperature, families.** At a fixed `β ≥ 0` with `y = (w - 1) tanh β < 1`, the ratio
tends to `1` along every family of codes with `n y^d → 0` and every choice of classes. Only the
rows of the `HX` and the distance `d` of the dual model enter. -/
theorem tendsto_classRatio_one (Q : ∀ j, CSSCode (ρ j) (ρ' j) (ι j)) {w : ℕ} (hw : 2 ≤ w)
    (hrowX : ∀ j r, (univ.filter fun i => (Q j).HX r i ≠ 0).card ≤ w) {d : J → ℕ}
    (hd : ∀ j (v : ι j → ZMod 2), (Q j).HX *ᵥ v = 0 → v ∉ rowSpace (Q j).HZ →
      d j ≤ (binSupp v).card) {β : ℝ} (hβ : 0 ≤ β) (hy : ((w : ℝ) - 1) * Real.tanh β < 1)
    (h : Tendsto (fun j => (Fintype.card (ι j) : ℝ) *
      (((w : ℝ) - 1) * Real.tanh β) ^ d j) l (𝓝 0))
    {c : ∀ j, ι j → ZMod 2} (hc : ∀ j, (Q j).HZ *ᵥ c j = 0) :
    Tendsto (fun j => (Q j).classRatio β (c j)) l (𝓝 1) := by
  have hε := tendsto_shareBound hw (tanh_nonneg hβ) hy h
  have hlim := tendsto_const_nhds (x := (1 : ℝ)).sub (hε.const_mul 2)
  rw [mul_zero, sub_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    (fun j => (Q j).le_classRatio hw (le_max_right _ _) (hrowX j)
      (fun v hv hvW => max_le (hd j v hv hvW) (one_le_card_of_notMem hvW)) hβ hy (hc j))
    fun j => (Q j).classRatio_le_one hβ (c j)

/-- **Two phases of a family of CSS codes.** Let the rows of the `HZ` have weight at most `w`,
those of the `HX` at most `w'`, and let the two distances `d` and `d'` grow faster than the
logarithm of the number of positions. Let `c j` be a nontrivial class of every code. Then
`Z_c / Z_0` tends to `0` for `(w - 1) exp (-2β) < 1`, and to `1` for `β ≥ 0` with
`(w' - 1) tanh β < 1`. For distances of the order of the logarithm the limits at a fixed `β`
in `tendsto_classRatio_zero` and `tendsto_classRatio_one` still apply where `n y^d → 0`. -/
theorem two_phases (Q : ∀ j, CSSCode (ρ j) (ρ' j) (ι j)) {w w' : ℕ} (hw : 2 ≤ w) (hw' : 2 ≤ w')
    (hrowZ : ∀ j r, (univ.filter fun i => (Q j).HZ r i ≠ 0).card ≤ w)
    (hrowX : ∀ j r, (univ.filter fun i => (Q j).HX r i ≠ 0).card ≤ w') {d d' : J → ℕ}
    (hd : ∀ j (v : ι j → ZMod 2), (Q j).HZ *ᵥ v = 0 → v ∉ rowSpace (Q j).HX →
      d j ≤ (binSupp v).card)
    (hd' : ∀ j (v : ι j → ZMod 2), (Q j).HX *ᵥ v = 0 → v ∉ rowSpace (Q j).HZ →
      d' j ≤ (binSupp v).card)
    (hgrow : Tendsto (fun j => (d j : ℝ) / Real.log (Fintype.card (ι j))) l atTop)
    (hgrow' : Tendsto (fun j => (d' j : ℝ) / Real.log (Fintype.card (ι j))) l atTop)
    {c : ∀ j, ι j → ZMod 2} (hc : ∀ j, (Q j).HZ *ᵥ c j = 0)
    (hcW : ∀ j, c j ∉ rowSpace (Q j).HX) :
    (∀ β : ℝ, ((w : ℝ) - 1) * Real.exp (-2 * β) < 1 →
      Tendsto (fun j => (Q j).classRatio β (c j)) l (𝓝 0)) ∧
    ∀ β : ℝ, 0 ≤ β → ((w' : ℝ) - 1) * Real.tanh β < 1 →
      Tendsto (fun j => (Q j).classRatio β (c j)) l (𝓝 1) := by
  have h1 : ∀ {u : ℕ}, 2 ≤ u → (0 : ℝ) ≤ (u : ℝ) - 1 := fun {u} hu => by
    have : (2 : ℝ) ≤ u := by exact_mod_cast hu
    linarith
  exact ⟨fun β hy => tendsto_classRatio_zero Q hw hrowZ hd hy (tendsto_mul_pow_of_growth hgrow
      (mul_nonneg (h1 hw) (Real.exp_pos _).le) hy) hc hcW,
    fun β hβ hy => tendsto_classRatio_one Q hw' hrowX hd' hβ hy (tendsto_mul_pow_of_growth hgrow'
      (mul_nonneg (h1 hw') (tanh_nonneg hβ)) hy) hc⟩

/-- **Two phases of the spin model.** `CSSCode.two_phases` for the partition functions of the
spin model of `HX` with and without the signs `c`. -/
theorem two_phases_spin [∀ j, Fintype (ρ j)] [∀ j, DecidableEq (ρ j)]
    (Q : ∀ j, CSSCode (ρ j) (ρ' j) (ι j)) {w w' : ℕ} (hw : 2 ≤ w) (hw' : 2 ≤ w')
    (hrowZ : ∀ j r, (univ.filter fun i => (Q j).HZ r i ≠ 0).card ≤ w)
    (hrowX : ∀ j r, (univ.filter fun i => (Q j).HX r i ≠ 0).card ≤ w') {d d' : J → ℕ}
    (hd : ∀ j (v : ι j → ZMod 2), (Q j).HZ *ᵥ v = 0 → v ∉ rowSpace (Q j).HX →
      d j ≤ (binSupp v).card)
    (hd' : ∀ j (v : ι j → ZMod 2), (Q j).HX *ᵥ v = 0 → v ∉ rowSpace (Q j).HZ →
      d' j ≤ (binSupp v).card)
    (hgrow : Tendsto (fun j => (d j : ℝ) / Real.log (Fintype.card (ι j))) l atTop)
    (hgrow' : Tendsto (fun j => (d' j : ℝ) / Real.log (Fintype.card (ι j))) l atTop)
    {c : ∀ j, ι j → ZMod 2} (hc : ∀ j, (Q j).HZ *ᵥ c j = 0)
    (hcW : ∀ j, c j ∉ rowSpace (Q j).HX) :
    (∀ β : ℝ, ((w : ℝ) - 1) * Real.exp (-2 * β) < 1 →
      Tendsto (fun j => spinSum (Q j).HX β (c j) / spinSum (Q j).HX β 0) l (𝓝 0)) ∧
    ∀ β : ℝ, 0 ≤ β → ((w' : ℝ) - 1) * Real.tanh β < 1 →
      Tendsto (fun j => spinSum (Q j).HX β (c j) / spinSum (Q j).HX β 0) l (𝓝 1) := by
  simp only [spinSum_div_eq_classRatio]
  exact two_phases Q hw hw' hrowZ hrowX hd hd' hgrow hgrow' hc hcW

/-- **The two windows are disjoint and ordered.** For a family as in `CSSCode.two_phases`, every
`β₁` with `(w' - 1) tanh β₁ < 1` is below every `β₀` with `(w - 1) exp (-2β₀) < 1`. Otherwise
`β₁` would lie in both windows and the ratio would have both limits. So no family satisfies these
hypotheses if the windows overlap, for example for `w = w' = 3`
(`two_le_sub_two_mul_sub_two`). -/
theorem window_lt [l.NeBot] (Q : ∀ j, CSSCode (ρ j) (ρ' j) (ι j)) {w w' : ℕ} (hw : 2 ≤ w)
    (hw' : 2 ≤ w')
    (hrowZ : ∀ j r, (univ.filter fun i => (Q j).HZ r i ≠ 0).card ≤ w)
    (hrowX : ∀ j r, (univ.filter fun i => (Q j).HX r i ≠ 0).card ≤ w') {d d' : J → ℕ}
    (hd : ∀ j (v : ι j → ZMod 2), (Q j).HZ *ᵥ v = 0 → v ∉ rowSpace (Q j).HX →
      d j ≤ (binSupp v).card)
    (hd' : ∀ j (v : ι j → ZMod 2), (Q j).HX *ᵥ v = 0 → v ∉ rowSpace (Q j).HZ →
      d' j ≤ (binSupp v).card)
    (hgrow : Tendsto (fun j => (d j : ℝ) / Real.log (Fintype.card (ι j))) l atTop)
    (hgrow' : Tendsto (fun j => (d' j : ℝ) / Real.log (Fintype.card (ι j))) l atTop)
    {c : ∀ j, ι j → ZMod 2} (hc : ∀ j, (Q j).HZ *ᵥ c j = 0)
    (hcW : ∀ j, c j ∉ rowSpace (Q j).HX) {β₀ β₁ : ℝ}
    (h₀ : ((w : ℝ) - 1) * Real.exp (-2 * β₀) < 1) (h₁ : ((w' : ℝ) - 1) * Real.tanh β₁ < 1) :
    β₁ < β₀ := by
  by_contra hcon
  push Not at hcon
  have hw1 : (1 : ℝ) ≤ (w : ℝ) - 1 := by
    have : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  have h2 : ((w : ℝ) - 1) * Real.exp (-2 * β₁) < 1 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by linarith)).trans_lt h₀
  have h3 : 0 ≤ β₁ := by
    by_contra hneg
    push Not at hneg
    have : 1 ≤ Real.exp (-2 * β₁) := Real.one_le_exp (by linarith)
    nlinarith
  obtain ⟨hA, hB⟩ := two_phases Q hw hw' hrowZ hrowX hd hd' hgrow hgrow' hc hcW
  exact zero_ne_one (tendsto_nhds_unique (hA β₁ h2) (hB β₁ h3 h₁))

/-- **A constraint on the row weights.** A family as in `CSSCode.two_phases` has
`2 ≤ (w - 2) (w' - 2)`. In particular both weights are at least three, and not both are three.
Otherwise the two windows of `β` would overlap. -/
theorem two_le_sub_two_mul_sub_two [l.NeBot] (Q : ∀ j, CSSCode (ρ j) (ρ' j) (ι j)) {w w' : ℕ}
    (hw : 2 ≤ w) (hw' : 2 ≤ w')
    (hrowZ : ∀ j r, (univ.filter fun i => (Q j).HZ r i ≠ 0).card ≤ w)
    (hrowX : ∀ j r, (univ.filter fun i => (Q j).HX r i ≠ 0).card ≤ w') {d d' : J → ℕ}
    (hd : ∀ j (v : ι j → ZMod 2), (Q j).HZ *ᵥ v = 0 → v ∉ rowSpace (Q j).HX →
      d j ≤ (binSupp v).card)
    (hd' : ∀ j (v : ι j → ZMod 2), (Q j).HX *ᵥ v = 0 → v ∉ rowSpace (Q j).HZ →
      d' j ≤ (binSupp v).card)
    (hgrow : Tendsto (fun j => (d j : ℝ) / Real.log (Fintype.card (ι j))) l atTop)
    (hgrow' : Tendsto (fun j => (d' j : ℝ) / Real.log (Fintype.card (ι j))) l atTop)
    {c : ∀ j, ι j → ZMod 2} (hc : ∀ j, (Q j).HZ *ᵥ c j = 0)
    (hcW : ∀ j, c j ∉ rowSpace (Q j).HX) :
    2 ≤ (w - 2) * (w' - 2) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hw
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hw'
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  by_contra hcon
  have hab : (a : ℝ) * b ≤ 1 := by exact_mod_cast (by omega : a * b ≤ 1)
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  have hb : (0 : ℝ) ≤ b := b.cast_nonneg
  have hlt : (b : ℝ) / (b + 2) < 1 / (a + 1) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨x, hx1, hx2⟩ := exists_between hlt
  have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx1
  rw [div_lt_iff₀ (by positivity)] at hx1
  rw [lt_div_iff₀ (by positivity)] at hx2
  have hexp : Real.exp (-2 * (-Real.log x / 2)) = x := by
    rw [show -2 * (-Real.log x / 2) = Real.log x by ring, Real.exp_log hx0]
  refine lt_irrefl _ (window_lt Q hw hw' hrowZ hrowX hd hd' hgrow hgrow' hc hcW
    (β₀ := -Real.log x / 2) (β₁ := -Real.log x / 2) ?_ ?_)
  · rw [hexp]
    push_cast
    linarith
  · rw [← one_sub_div_one_add_exp, hexp, ← mul_div_assoc, div_lt_one (by linarith)]
    push_cast
    linarith

end Family

end CSSCode

end SKEFTHawking.FaultTolerance
