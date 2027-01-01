/-
The four-dimensional toric code without active correction; one decoding step at the end. Below an
explicit temperature the time until a logical failure grows exponentially with the size.

Setting. The qubits are the faces of the `L⁴` torus. Every violated check costs the energy
`2J`, so a set of errors with `m` violated checks has the thermal weight `x ^ m` with
`x = exp (-2βJ)`. Two independent baths flip single qubits by `X` and by `Z`, each at rate
at most `r` and with detailed balance. The errors of one type then form a classical
reversible Markov chain on sets of faces. A bath that flips a qubit by `X` and `Z` in one step
(`Y`) is not covered. The code is used through `LogicalFailure` of the two error vectors: no
statement about density matrices or encoded superpositions here; see `FourDToricStoredState`.

* `sum_not_small_le`: if `7x < 1`, the violated checks have a cluster of at least `ℓ`
  elements with thermal probability at most `ε = (4L⁴/ℓ) x (7x)^(ℓ-1) / (1 - 7x)`.
* `xError_wrong_class_le`, `zError_wrong_class_le`: start one chain from the thermal law
  conditioned on clusters of fewer than `ℓ < L` elements and on one class of logical
  operators. At time `t` the decoder finds another class with probability at most
  `384 r t L⁴ ε / (1 - ε)`. The factor is `6L⁴` qubits times `64` classes.
* `logicalFailure_le`: for both chains together the failure probability is at most
  `768 r t L⁴ ε / (1 - ε)`.
* `exists_forall_logicalFailure_le`: hence the code works for times that grow like `b ^ L`
  for every `b` with `7 x b < 1`. `exists_exponential_memory` says that such a `b > 1`
  exists at every temperature `kT < 2J / ln 7`.
* `heatBath_spec`: a dynamics with all the required properties exists.
  `heatBath_ten_logicalFailure_le` evaluates the bound for it on the `10⁴` torus.

The start is thermal within the sector, not a perfect code state. The condition `7x < 1`
comes from counting trails in a graph of degree `8` and is sufficient only. Nothing is said
about higher temperatures. The argument is the standard one for passive quantum memories:
Dennis, Kitaev, Landahl and Preskill, J. Math. Phys. 43, 4452 (2002); Alicki, Horodecki,
Horodecki and Horodecki, Open Syst. Inf. Dyn. 17, 1 (2010); Chesi, Loss, Bravyi and Terhal,
New J. Phys. 12, 025013 (2010). Nothing here is claimed as new.
-/

import SKEFTHawking.FaultTolerance.FourDToricCode
import SKEFTHawking.ReversibleExit

noncomputable section

namespace SKEFTHawking.FaultTolerance

open Finset Matrix ReversibleExit

/-! ### Thermal errors of a check matrix -/

namespace ThermalChecks

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]

/-- The energy of the error `e`: every check contributes `-J` if it is satisfied and `J` if
it is violated. -/
def energy (H : Matrix ρ ι (ZMod 2)) (J : ℝ) (e : ι → ZMod 2) : ℝ :=
  -J * ∑ c, spin ((H *ᵥ e) c)

/-- The thermal law of the errors at inverse temperature `β`. -/
def thermal (H : Matrix ρ ι (ZMod 2)) (β J : ℝ) (e : ι → ZMod 2) : ℝ :=
  Real.exp (-β * energy H J e) / ∑ e', Real.exp (-β * energy H J e')

omit [DecidableEq ι] in
/-- The energy is `2J` per violated check, up to a constant. -/
theorem energy_eq [DecidableEq ρ] (H : Matrix ρ ι (ZMod 2)) (J : ℝ) (e : ι → ZMod 2) :
    energy H J e = -J * Fintype.card ρ + 2 * J * (binSupp (H *ᵥ e)).card := by
  have h1 : ∀ c, spin ((H *ᵥ e) c) = 1 - 2 * if (H *ᵥ e) c ≠ 0 then 1 else 0 := fun c => by
    rw [spin]
    by_cases h : (H *ᵥ e) c = 0
    · simp [h]
    · simp only [h, ite_false, ne_eq, not_false_eq_true, ite_true]; norm_num
  have h2 : ((binSupp (H *ᵥ e)).card : ℝ) = ∑ c, if (H *ᵥ e) c ≠ 0 then 1 else 0 := by
    rw [binSupp, card_filter]; push_cast; rfl
  rw [energy, sum_congr rfl fun c _ => h1 c, sum_sub_distrib, ← mul_sum, ← h2, sum_const,
    card_univ, nsmul_eq_mul]
  ring

/-- The thermal weight is `x` to the number of violated checks, `x = exp (-2βJ)`. -/
theorem thermal_eq [DecidableEq ρ] (H : Matrix ρ ι (ZMod 2)) (β J : ℝ) (e : ι → ZMod 2) :
    thermal H β J e = Real.exp (-(2 * β * J)) ^ (binSupp (H *ᵥ e)).card /
      ∑ e', Real.exp (-(2 * β * J)) ^ (binSupp (H *ᵥ e')).card := by
  have h : ∀ e', Real.exp (-β * energy H J e') = Real.exp (β * J * Fintype.card ρ) *
      Real.exp (-(2 * β * J)) ^ (binSupp (H *ᵥ e')).card := fun e' => by
    rw [energy_eq, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1; ring
  rw [thermal, sum_congr rfl fun e' _ => h e', h e, ← mul_sum,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Every error has positive thermal probability. -/
theorem thermal_pos (H : Matrix ρ ι (ZMod 2)) (β J : ℝ) (e : ι → ZMod 2) : 0 < thermal H β J e :=
  div_pos (Real.exp_pos _) (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)

/-- The thermal probabilities add up to one. -/
theorem sum_thermal (H : Matrix ρ ι (ZMod 2)) (β J : ℝ) : ∑ e, thermal H β J e = 1 := by
  simp only [thermal]
  rw [← sum_div]
  exact div_self (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'

/-- **Peierls bound for any check matrix.** The violated checks contain a given set `T` with
thermal probability at most `x ^ |T|`, `x = exp (-2βJ) ≤ 1`. -/
theorem sum_thermal_subset_le [DecidableEq ρ] (H : Matrix ρ ι (ZMod 2)) {β J : ℝ}
    (hx : Real.exp (-(2 * β * J)) ≤ 1) (T : Finset ρ) :
    ∑ e with T ⊆ binSupp (H *ᵥ e), thermal H β J e ≤ Real.exp (-(2 * β * J)) ^ T.card := by
  simp_rw [thermal_eq]
  rw [← sum_div, div_le_iff₀ (sum_pos (fun _ _ => pow_pos (Real.exp_pos _) _) univ_nonempty)]
  exact sum_subset_binSupp_le H.mulVecLin.toAddMonoidHom T (Real.exp_pos _).le hx

omit [Fintype ρ] in
/-- Only single qubits flip, each at rate at most `r`. -/
structure IsSingleFlip (Q : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ) (r : ℝ) : Prop where
  /-- Every flip has rate at most `r`. -/
  rate_le : ∀ e i, Q e (e + Pi.single i 1) ≤ r
  /-- Other transitions do not occur. -/
  eq_zero : ∀ e e', e ≠ e' → (∀ i, e' ≠ e + Pi.single i 1) → Q e e' = 0

omit [Fintype ι] in
private theorem flip_ne (e : ι → ZMod 2) (i : ι) : e ≠ e + Pi.single i 1 := fun h => by
  have h1 := congrFun h i
  rw [Pi.add_apply, Pi.single_eq_same] at h1
  exact one_ne_zero (left_eq_add.1 h1)

omit [Fintype ι] in
private theorem flip_flip (e : ι → ZMod 2) (i : ι) : e + Pi.single i 1 + Pi.single i 1 = e := by
  funext j
  rw [Pi.add_apply, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]

omit [Fintype ι] in
private theorem flip_injective (e : ι → ZMod 2) :
    Function.Injective fun i => e + Pi.single i 1 := fun i j h => by
  have h1 := congrFun (add_left_cancel h) i
  rw [Pi.single_eq_same, Pi.single_apply] at h1
  by_contra hne
  rw [ite_eq_right hne] at h1
  exact one_ne_zero h1

/-- The total rate from one state into a set of other states is at most `r` per qubit. -/
theorem IsSingleFlip.sum_le {Q : Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ} {r : ℝ}
    (h : IsSingleFlip Q r) (hQ : IsGenerator Q) {G : Finset (ι → ZMod 2)} {e : ι → ZMod 2}
    (he : e ∉ G) : ∑ e' ∈ G, Q e e' ≤ Fintype.card ι * r := by
  classical
  calc ∑ e' ∈ G, Q e e'
      = ∑ e' ∈ G ∩ univ.image fun i => e + Pi.single i 1, Q e e' :=
        (sum_subset inter_subset_left fun e' he' h' => h.eq_zero e e' (fun h1 => he (h1 ▸ he'))
          fun i hi => h' (mem_inter.2 ⟨he', mem_image.2 ⟨i, mem_univ i, hi.symm⟩⟩)).symm
    _ ≤ ∑ e' ∈ univ.image fun i => e + Pi.single i 1, Q e e' :=
        sum_le_sum_of_subset_of_nonneg inter_subset_right fun e' he' _ => by
          obtain ⟨i, -, rfl⟩ := mem_image.1 he'
          exact hQ.rate_nonneg _ _ (flip_ne e i)
    _ = ∑ i, Q e (e + Pi.single i 1) := sum_image fun i _ j _ h => flip_injective e h
    _ ≤ ∑ _i : ι, r := sum_le_sum fun i _ => h.rate_le e i
    _ = Fintype.card ι * r := by rw [sum_const, card_univ, nsmul_eq_mul]

open Classical in
/-- Rates of the heat-bath dynamics between different states. -/
private def heatRate (H : Matrix ρ ι (ZMod 2)) (β J r : ℝ) (e e' : ι → ZMod 2) : ℝ :=
  if ∃ i, e' = e + Pi.single i 1 then
    r * thermal H β J e' / (thermal H β J e + thermal H β J e') else 0

/-- Heat-bath dynamics: each qubit is flipped with rate `r · π(e') / (π(e) + π(e'))`, where
`e'` is the error after the flip. -/
def heatBath (H : Matrix ρ ι (ZMod 2)) (β J r : ℝ) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℝ := fun e e' =>
  if e = e' then -∑ d ∈ univ.erase e, heatRate H β J r e d else heatRate H β J r e e'

/-- The heat-bath dynamics is a generator with detailed balance that flips single qubits at
rate at most `r`, at every temperature and for every `r ≥ 0`. -/
theorem heatBath_spec (H : Matrix ρ ι (ZMod 2)) (β J : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IsGenerator (heatBath H β J r) ∧
      (∀ e e', thermal H β J e * heatBath H β J r e e' =
        thermal H β J e' * heatBath H β J r e' e) ∧
      IsSingleFlip (heatBath H β J r) r := by
  classical
  have hp := thermal_pos H β J
  refine ⟨⟨fun e e' h => ?_, fun e => ?_⟩, fun e e' => ?_, ⟨fun e i => ?_, fun e e' h hi => ?_⟩⟩
  · rw [heatBath, ite_eq_right h, heatRate]
    split_ifs
    · have := hp e; have := hp e'; positivity
    · exact le_rfl
  · have h1 : ∑ d ∈ univ.erase e, heatBath H β J r e d = ∑ d ∈ univ.erase e, heatRate H β J r e d :=
      sum_congr rfl fun d hd => ite_eq_right (ne_of_mem_erase hd).symm
    rw [← add_sum_erase _ _ (mem_univ e), h1, heatBath, ite_eq_left rfl]
    exact neg_add_cancel _
  · by_cases h : e = e'
    · rw [h]
    rw [heatBath, heatBath, ite_eq_right h, ite_eq_right (Ne.symm h), heatRate, heatRate]
    have hiff : (∃ i, e' = e + Pi.single i 1) ↔ ∃ i, e = e' + Pi.single i 1 :=
      ⟨fun ⟨i, hi⟩ => ⟨i, by rw [hi, flip_flip]⟩, fun ⟨i, hi⟩ => ⟨i, by rw [hi, flip_flip]⟩⟩
    by_cases h1 : ∃ i, e' = e + Pi.single i 1
    · rw [ite_eq_left h1, ite_eq_left (hiff.1 h1), add_comm (thermal H β J e')]
      ring
    · rw [ite_eq_right h1, ite_eq_right (mt hiff.2 h1), mul_zero, mul_zero]
  · rw [heatBath, ite_eq_right (flip_ne e i), heatRate, ite_eq_left ⟨i, rfl⟩,
      div_le_iff₀ (add_pos (hp _) (hp _))]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hp _).le) hr
  · rw [heatBath, ite_eq_right h, heatRate]
    exact ite_eq_right fun ⟨i, h'⟩ => hi i h'

end ThermalChecks

namespace FourDToric

open TorusCells ThermalChecks

variable {L : ℕ} [NeZero L]

/-! ### Weights of the sectors -/

/-- The bound on the thermal probability of a cluster of at least `ℓ` violated checks. -/
def clusterBound (L ℓ : ℕ) (x : ℝ) : ℝ :=
  4 * (L : ℝ) ^ 4 / ℓ * (x * (7 * x) ^ (ℓ - 1) / (1 - 7 * x))

private theorem card_edge : (Fintype.card (Edge L) : ℝ) = 4 * (L : ℝ) ^ 4 := by
  rw [Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  norm_num [mul_comm]

private theorem card_face : (Fintype.card (Face L) : ℝ) = 6 * (L : ℝ) ^ 4 := by
  rw [Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  norm_num [mul_comm, Nat.choose]

open Classical in
/-- **Large clusters are rare in the thermal law.** For `x = exp (-2βJ)` and `7x < 1` the
violated checks have a cluster of at least `ℓ ≥ 1` elements with probability at most
`(4L⁴/ℓ) x (7x)^(ℓ-1) / (1 - 7x)`. -/
theorem sum_not_small_le (hL : 2 ≤ L) {β J : ℝ} (hx : 7 * Real.exp (-(2 * β * J)) < 1) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    ∑ e : Face L → ZMod 2 with ¬SmallClusters ℓ e, thermal (code L).HZ β J e ≤
      clusterBound L ℓ (Real.exp (-(2 * β * J))) := by
  have hx0 := (Real.exp_pos (-(2 * β * J))).le
  have h := sum_exists_cluster_le (hasEnds_bdMatrix (n := 4) hL) (k := 7)
    (fun v => card_row_bdMatrix_le (k := 0) v) hx0 (by exact_mod_cast hx) hℓ
    (p := thermal (code L).HZ β J) (fun e => (thermal_pos _ β J e).le) (F := syndrome)
    fun T _ _ => sum_thermal_subset_le (code L).HZ (by linarith) T
  rw [card_edge] at h
  refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) (h.trans (le_of_eq ?_))
  · ext e
    simp [SmallClusters]
  · simp [clusterBound]

open Classical in
/-- The errors with small clusters for which the decoder leaves the class of `z`. -/
def sectorX (L : ℕ) [NeZero L] (ℓ : ℕ) (z : Face L → ZMod 2) : Finset (Face L → ZMod 2) :=
  univ.filter fun e => SmallClusters ℓ e ∧
    e + decode ((code L).HZ *ᵥ e) + z ∈ CSSCode.rowSpace (code L).HX

open Classical in
/-- The same sector for `Z`-type errors: clusters are those of the dual lattice. -/
def sectorZ (L : ℕ) [NeZero L] (ℓ : ℕ) (z : Face L → ZMod 2) : Finset (Face L → ZMod 2) :=
  univ.filter fun e => SmallClusters ℓ (e ∘ dualFace) ∧
    e + decodeZ ((code L).HX *ᵥ e) + z ∈ CSSCode.rowSpace (code L).HZ

open Classical in
/-- **The 64 classes are equally likely** among errors with small clusters. -/
theorem card_mul_sum_sectorX (β J : ℝ) {ℓ : ℕ} (hℓ : ℓ ≤ L) {z : Face L → ZMod 2}
    (hz : (code L).HZ *ᵥ z = 0) :
    64 * ∑ e ∈ sectorX L ℓ z, thermal (code L).HZ β J e =
      1 - ∑ e : Face L → ZMod 2 with ¬SmallClusters ℓ e, thermal (code L).HZ β J e := by
  have hclosed : ∀ e : Face L → ZMod 2, SmallClusters ℓ e →
      (code L).HZ *ᵥ (e + decode ((code L).HZ *ᵥ e) + z) = 0 := fun e he => by
    rw [mulVec_add, hz, add_zero]
    exact bdMatrix_mulVec_residual hℓ he
  have hsyn : ∀ (e : Face L → ZMod 2) (w : Pair → ZMod 2),
      (code L).HZ *ᵥ (e + flat L w) = (code L).HZ *ᵥ e := fun e w => by
    rw [mulVec_add, HZ_mulVec_flat, add_zero]
  have hsmall : ∀ (e : Face L → ZMod 2) (w : Pair → ZMod 2),
      SmallClusters ℓ (e + flat L w) ↔ SmallClusters ℓ e := fun e w => by
    have h : syndrome (e + flat L w) = syndrome e := congrArg binSupp (hsyn e w)
    rw [SmallClusters, h, SmallClusters]
  have hinv : ∀ (e : Face L → ZMod 2) (w : Pair → ZMod 2), e + flat L w + flat L w = e :=
    fun e w => funext fun f => by
      rw [Pi.add_apply, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hweight : ∀ (e : Face L → ZMod 2) (w : Pair → ZMod 2),
      thermal (code L).HZ β J (e + flat L w) = thermal (code L).HZ β J e := fun e w => by
    rw [thermal_eq, thermal_eq, hsyn]
  -- each class is a translate of the class of `z`
  have hclass : ∀ w : Pair → ZMod 2, ∑ e : Face L → ZMod 2 with SmallClusters ℓ e ∧
      e + decode ((code L).HZ *ᵥ e) + z + flat L w ∈ CSSCode.rowSpace (code L).HX,
        thermal (code L).HZ β J e = ∑ e ∈ sectorX L ℓ z, thermal (code L).HZ β J e := fun w => by
    have hmove : ∀ e : Face L → ZMod 2,
        e + flat L w + decode ((code L).HZ *ᵥ (e + flat L w)) + z =
          e + decode ((code L).HZ *ᵥ e) + z + flat L w := fun e => by rw [hsyn]; abel
    refine sum_nbij' (fun e => e + flat L w) (fun e => e + flat L w) ?_ ?_
      (fun e _ => hinv e w) (fun e _ => hinv e w) fun e _ => (hweight e w).symm
    · intro e he
      simp only [sectorX, mem_filter, mem_univ, true_and] at he ⊢
      rw [hsmall, hmove]; exact he
    · intro e he
      simp only [sectorX, mem_filter, mem_univ, true_and] at he ⊢
      rw [hsmall, hmove, hinv]; exact he
  have hsum : ∑ w : Pair → ZMod 2, ∑ e : Face L → ZMod 2 with SmallClusters ℓ e ∧
      e + decode ((code L).HZ *ᵥ e) + z + flat L w ∈ CSSCode.rowSpace (code L).HX,
        thermal (code L).HZ β J e =
      ∑ e : Face L → ZMod 2 with SmallClusters ℓ e, thermal (code L).HZ β J e := by
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : SmallClusters ℓ e
    · obtain ⟨w, hw, huniq⟩ := existsUnique_flat (hclosed e he)
      rw [sum_eq_single_of_mem w (mem_univ w) fun w' _ hw' =>
        ite_eq_right fun h => hw' (huniq w' h.2), ite_eq_left ⟨he, hw⟩, ite_eq_left he]
    · rw [ite_eq_right he]
      exact sum_eq_zero fun w _ => ite_eq_right fun h => he h.1
  have hcard : (Fintype.card (Pair → ZMod 2) : ℝ) = 64 := by
    rw [Fintype.card_fun, Fintype.card_finset_len, ZMod.card, Fintype.card_fin]
    norm_num [Nat.choose]
  rw [sum_congr rfl fun w _ => hclass w, sum_const, card_univ, nsmul_eq_mul, hcard] at hsum
  have h2 := sum_filter_add_sum_filter_not univ (fun e : Face L → ZMod 2 => SmallClusters ℓ e)
    (thermal (code L).HZ β J)
  rw [sum_thermal] at h2
  linarith

/-! ### One type of errors -/

omit [NeZero L] in
private theorem add_mem_iff {W : Submodule (ZMod 2) (Face L → ZMod 2)} {u v : Face L → ZMod 2}
    (h : u + v ∈ W) : u ∈ W ↔ v ∈ W :=
  ⟨fun hu => (W.add_mem_iff_right hu).1 h, fun hv => (W.add_mem_iff_left hv).1 h⟩

open Classical in
/-- The bound for a check matrix that agrees with `HZ` after a relabelling `g` of the
qubits. -/
private theorem wrong_class_le_aux {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    {H : Matrix ρ (Face L) (ZMod 2)} (g : Equiv.Perm (Face L))
    (hg : ∀ e, (binSupp (H *ᵥ e)).card = (binSupp ((code L).HZ *ᵥ (e ∘ g))).card) {β J : ℝ}
    (hx : 7 * Real.exp (-(2 * β * J)) < 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓL : ℓ < L)
    (hε : clusterBound L ℓ (Real.exp (-(2 * β * J))) < 1)
    {Q : Matrix (Face L → ZMod 2) (Face L → ZMod 2) ℝ} (hQ : IsGenerator Q)
    (hbal : ∀ e e', thermal H β J e * Q e e' = thermal H β J e' * Q e' e) {r : ℝ}
    (hflip : IsSingleFlip Q r) {z : Face L → ZMod 2} (hz : (code L).HZ *ᵥ z = 0) {t : ℝ}
    (ht : 0 ≤ t) {G : Finset (Face L → ZMod 2)} (hG : ∀ e, e ∈ G ↔ e ∘ g ∈ sectorX L ℓ z) :
    ∑ e with ¬TorusCells.residual (e ∘ g) + z ∈ CSSCode.rowSpace (code L).HX,
      law Q (thermal H β J) G t e ≤
        384 * r * t * (L : ℝ) ^ 4 * (clusterBound L ℓ (Real.exp (-(2 * β * J))) /
          (1 - clusterBound L ℓ (Real.exp (-(2 * β * J))))) := by
  have hL : 2 ≤ L := by omega
  set ε := clusterBound L ℓ (Real.exp (-(2 * β * J))) with hεdef
  let E : (Face L → ZMod 2) ≃ (Face L → ZMod 2) := Equiv.arrowCongr g.symm (Equiv.refl _)
  have hE : ∀ e, E e = e ∘ g := fun e => rfl
  have hπ : ∀ e, thermal H β J e = thermal (code L).HZ β J (e ∘ g) := fun e => by
    rw [thermal_eq, thermal_eq, hg]
    congr 1
    exact Fintype.sum_equiv E _ _ fun e' => by rw [hg, hE]
  -- sums over the relabelled errors
  have hsum : ∀ (p : (Face L → ZMod 2) → Prop) [DecidablePred p]
      [DecidablePred fun e : Face L → ZMod 2 => p (e ∘ g)],
      ∑ e with p (e ∘ g), thermal H β J e = ∑ e with p e, thermal (code L).HZ β J e := by
    intro p _ _
    rw [sum_filter, sum_filter]
    exact Fintype.sum_equiv E _ _ fun e => by rw [hπ, hE]; congr
  let B : Finset (Face L → ZMod 2) := univ.filter fun e => ¬SmallClusters ℓ (e ∘ g)
  set b := ∑ e ∈ B, thermal H β J e with hb
  have hb' : b = ∑ e : Face L → ZMod 2 with ¬SmallClusters ℓ e, thermal (code L).HZ β J e :=
    hsum fun e => ¬SmallClusters ℓ e
  have hbad : b ≤ ε := hb'.trans_le (sum_not_small_le hL hx hℓ)
  have hb0 : 0 ≤ b := sum_nonneg fun e _ => (thermal_pos H β J e).le
  have hGsum : 64 * ∑ e ∈ G, thermal H β J e = 1 - b := by
    have h1 : G = univ.filter fun e => e ∘ g ∈ sectorX L ℓ z := by ext e; simp [hG]
    have h2 : ∑ e ∈ G, thermal H β J e = ∑ e ∈ sectorX L ℓ z, thermal (code L).HZ β J e := by
      rw [h1, hsum fun e => e ∈ sectorX L ℓ z]
      exact sum_congr (by ext e; simp) fun _ _ => rfl
    rw [h2, hb']
    exact card_mul_sum_sectorX β J hℓL.le hz
  have hr : 0 ≤ r := (hQ.rate_nonneg _ _ (flip_ne 0 (0, ⟨{0, 1}, rfl⟩))).trans (hflip.rate_le 0 _)
  have hmem : ∀ e, e ∈ G ↔ SmallClusters ℓ (e ∘ g) ∧
      TorusCells.residual (e ∘ g) + z ∈ CSSCode.rowSpace (code L).HX := fun e => by
    rw [hG, sectorX, mem_filter]; simp only [mem_univ, true_and]; rfl
  have h := wrong_readout_le hQ (fun e => (thermal_pos H β J e).le) hbal (G := G) (B := B)
    (by linarith) (R := Fintype.card (Face L) * r)
    (D := fun e => decide (TorusCells.residual (e ∘ g) + z ∈ CSSCode.rowSpace (code L).HX))
    (d := true)
    (by
      intro e he e' he' heB
      rw [hmem] at he he'
      have hs' : SmallClusters ℓ (e' ∘ g) := by
        by_contra h1
        exact heB (mem_filter.2 ⟨mem_univ _, h1⟩)
      refine hflip.eq_zero e e' (fun h => he' (h ▸ he)) fun f hf => he' ⟨hs', ?_⟩
      subst hf
      have h1 : (e + Pi.single f 1) ∘ g = e ∘ g + Pi.single (g.symm f) 1 := by
        funext f'
        simp [Pi.single_apply, Equiv.eq_symm_apply]
      rw [h1] at hs' ⊢
      obtain ⟨c, hc⟩ := residual_flip hℓL he.1 hs'
      refine (add_mem_iff ?_).1 he.2
      have h2 : TorusCells.residual (e ∘ g) + z +
          (TorusCells.residual (e ∘ g + Pi.single (g.symm f) 1) + z) = bdMatrix 4 L 2 *ᵥ c := by
        rw [hc]
        funext f'
        have h3 := CharTwo.add_self_eq_zero (z f')
        simp only [Pi.add_apply]
        linear_combination h3
      rw [h2]
      exact mem_rowSpace_HX.2 ⟨c, rfl⟩)
    (by positivity) (fun e _ he => hflip.sum_le hQ he)
    (fun e he => decide_eq_true ((hmem e).1 he).2) ht
  have h0 : ∑ e with ¬TorusCells.residual (e ∘ g) + z ∈ CSSCode.rowSpace (code L).HX,
      law Q (thermal H β J) G t e = ∑ e with decide (TorusCells.residual (e ∘ g) + z ∈
        CSSCode.rowSpace (code L).HX) ≠ true, law Q (thermal H β J) G t e :=
    sum_congr (by ext e; simp) fun _ _ => rfl
  rw [h0]
  refine h.trans ?_
  rw [← hb, card_face]
  have hG' : ∑ e ∈ G, thermal H β J e = (1 - b) / 64 := by linarith
  have h1 : b / (1 - b) ≤ ε / (1 - ε) :=
    div_le_div₀ (hb0.trans hbad) hbad (by linarith) (by linarith)
  have h2 : 1 - b ≠ 0 := by linarith
  calc t * (6 * (L : ℝ) ^ 4 * r * b) / ∑ e ∈ G, thermal H β J e
      = 384 * r * t * (L : ℝ) ^ 4 * (b / (1 - b)) := by rw [hG']; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

open Classical in
/-- **`X`-type errors keep their class.** Let single qubits flip with rates at most `r` and
detailed balance for the thermal law, let `7x < 1` for `x = exp (-2βJ)`, and let
`1 ≤ ℓ < L` with `ε = clusterBound L ℓ x < 1`. Start from the thermal law conditioned on
clusters of fewer than `ℓ` violated checks and on the class of `z` after decoding. At time
`t` the decoder leaves another class with probability at most `384 r t L⁴ ε / (1 - ε)`. -/
theorem xError_wrong_class_le {β J : ℝ} (hx : 7 * Real.exp (-(2 * β * J)) < 1) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓL : ℓ < L) (hε : clusterBound L ℓ (Real.exp (-(2 * β * J))) < 1)
    {Q : Matrix (Face L → ZMod 2) (Face L → ZMod 2) ℝ} (hQ : IsGenerator Q)
    (hbal : ∀ e e', thermal (code L).HZ β J e * Q e e' = thermal (code L).HZ β J e' * Q e' e)
    {r : ℝ} (hflip : IsSingleFlip Q r) {z : Face L → ZMod 2} (hz : (code L).HZ *ᵥ z = 0) {t : ℝ}
    (ht : 0 ≤ t) :
    ∑ e with e + decode ((code L).HZ *ᵥ e) + z ∉ CSSCode.rowSpace (code L).HX,
      law Q (thermal (code L).HZ β J) (sectorX L ℓ z) t e ≤
        384 * r * t * (L : ℝ) ^ 4 * (clusterBound L ℓ (Real.exp (-(2 * β * J))) /
          (1 - clusterBound L ℓ (Real.exp (-(2 * β * J))))) :=
  wrong_class_le_aux (Equiv.refl _) (fun _ => rfl) hx hℓ hℓL hε hQ hbal hflip hz ht fun _ => Iff.rfl

private theorem card_binSupp_HX (e : Face L → ZMod 2) :
    (binSupp ((code L).HX *ᵥ e)).card = (binSupp ((code L).HZ *ᵥ (e ∘ dualFace))).card := by
  refine (card_equiv dualEdge fun r => ?_).symm
  rw [mem_binSupp, mem_binSupp, ← HX_mulVec_dual]; rfl

private theorem HZ_mulVec_dual_eq_zero {z : Face L → ZMod 2} (hz : (code L).HX *ᵥ z = 0) :
    (code L).HZ *ᵥ (z ∘ dualFace) = 0 := by
  rw [← HX_mulVec_dual, hz]; rfl

open Classical in
/-- **`Z`-type errors keep their class.** The statement of `xError_wrong_class_le` with the
roles of edges and cubes exchanged. -/
theorem zError_wrong_class_le {β J : ℝ} (hx : 7 * Real.exp (-(2 * β * J)) < 1) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓL : ℓ < L) (hε : clusterBound L ℓ (Real.exp (-(2 * β * J))) < 1)
    {Q : Matrix (Face L → ZMod 2) (Face L → ZMod 2) ℝ} (hQ : IsGenerator Q)
    (hbal : ∀ e e', thermal (code L).HX β J e * Q e e' = thermal (code L).HX β J e' * Q e' e)
    {r : ℝ} (hflip : IsSingleFlip Q r) {z : Face L → ZMod 2} (hz : (code L).HX *ᵥ z = 0) {t : ℝ}
    (ht : 0 ≤ t) :
    ∑ e with e + decodeZ ((code L).HX *ᵥ e) + z ∉ CSSCode.rowSpace (code L).HZ,
      law Q (thermal (code L).HX β J) (sectorZ L ℓ z) t e ≤
        384 * r * t * (L : ℝ) ^ 4 * (clusterBound L ℓ (Real.exp (-(2 * β * J))) /
          (1 - clusterBound L ℓ (Real.exp (-(2 * β * J))))) := by
  simp only [decodeZ_mem_iff]
  refine wrong_class_le_aux dualFace card_binSupp_HX hx hℓ hℓL hε hQ hbal hflip
    (HZ_mulVec_dual_eq_zero hz) ht fun e => ?_
  simp only [sectorX, sectorZ, mem_filter, mem_univ, true_and, decodeZ_mem_iff]
  rfl

/-! ### Logical failure of the code without active correction -/

private theorem sum_sector_pos {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (H : Matrix ρ (Face L) (ZMod 2)) (β J : ℝ) {G : Finset (Face L → ZMod 2)} (hG : G.Nonempty) :
    0 < ∑ e ∈ G, thermal H β J e := sum_pos (fun e _ => thermal_pos H β J e) hG

/-- The error `0` lies in the trivial sector of the `X`-type errors. -/
theorem zero_mem_sectorX {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : (0 : Face L → ZMod 2) ∈ sectorX L ℓ 0 := by
  have h0 : syndrome (0 : Face L → ZMod 2) = ∅ := by
    rw [syndrome, mulVec_zero]; ext; simp
  have hc : clusters (bdMatrix 4 L 0) (binSupp (0 : Edge L → ZMod 2)) = ∅ := by
    refine eq_empty_of_forall_notMem fun C hC => ?_
    obtain ⟨h1, h2, -⟩ := mem_clusters.1 hC
    obtain ⟨e, he⟩ := h2
    simpa using h1 he
  simp only [sectorX, mem_filter, mem_univ, true_and]
  refine ⟨fun T hT _ _ => ?_, ?_⟩
  · rw [h0, subset_empty] at hT
    rw [hT, card_empty]; omega
  · rw [mulVec_zero, decode, hc, sum_empty, add_zero, add_zero]
    exact Submodule.zero_mem _

/-- The error `0` lies in the trivial sector of the `Z`-type errors. -/
theorem zero_mem_sectorZ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : (0 : Face L → ZMod 2) ∈ sectorZ L ℓ 0 := by
  have h := zero_mem_sectorX (L := L) hℓ
  simp only [sectorX, sectorZ, mem_filter, mem_univ, true_and, decodeZ_mem_iff] at h ⊢
  exact h

open Classical in
/-- **Logical failure of the four-dimensional toric code without active correction.** This is a
statement about two error strings; no statement about density matrices or encoded superpositions
here; see `FourDToricStoredState`. Let `X`-type and `Z`-type errors evolve independently, each
with single flips at rate at most `r` and detailed balance, let `7x < 1` for
`x = exp (-2βJ)`, and let `1 ≤ ℓ < L` with `ε = clusterBound L ℓ x < 1`. Both start from
the thermal law conditioned on clusters of fewer than `ℓ` violated checks and on a trivial class
after decoding. At time `t` the decoders `decode` and `decodeZ` leave a nontrivial
logical operator with probability at most `768 r t L⁴ ε / (1 - ε)`. -/
theorem logicalFailure_le {β J : ℝ} (hx : 7 * Real.exp (-(2 * β * J)) < 1) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓL : ℓ < L) (hε : clusterBound L ℓ (Real.exp (-(2 * β * J))) < 1)
    {QX QZ : Matrix (Face L → ZMod 2) (Face L → ZMod 2) ℝ} (hQX : IsGenerator QX)
    (hQZ : IsGenerator QZ)
    (hbalX : ∀ e e', thermal (code L).HZ β J e * QX e e' = thermal (code L).HZ β J e' * QX e' e)
    (hbalZ : ∀ e e', thermal (code L).HX β J e * QZ e e' = thermal (code L).HX β J e' * QZ e' e)
    {r : ℝ} (hflipX : IsSingleFlip QX r) (hflipZ : IsSingleFlip QZ r) {t : ℝ} (ht : 0 ≤ t) :
    ∑ p : (Face L → ZMod 2) × (Face L → ZMod 2) with
        (code L).LogicalFailure decode decodeZ p.1 p.2,
      law QX (thermal (code L).HZ β J) (sectorX L ℓ 0) t p.1 *
        law QZ (thermal (code L).HX β J) (sectorZ L ℓ 0) t p.2 ≤
        768 * r * t * (L : ℝ) ^ 4 * (clusterBound L ℓ (Real.exp (-(2 * β * J))) /
          (1 - clusterBound L ℓ (Real.exp (-(2 * β * J))))) := by
  have hX := xError_wrong_class_le hx hℓ hℓL hε hQX hbalX hflipX (mulVec_zero _) ht
  have hZ := zError_wrong_class_le hx hℓ hℓL hε hQZ hbalZ hflipZ (mulVec_zero _) ht
  simp only [add_zero] at hX hZ
  set μ := law QX (thermal (code L).HZ β J) (sectorX L ℓ 0) t with hμ
  set ν := law QZ (thermal (code L).HX β J) (sectorZ L ℓ 0) t with hν
  have hμ0 : ∀ e, 0 ≤ μ e := law_nonneg hQX.rate_nonneg (fun e => (thermal_pos _ β J e).le) _ ht
  have hν0 : ∀ e, 0 ≤ ν e := law_nonneg hQZ.rate_nonneg (fun e => (thermal_pos _ β J e).le) _ ht
  have hμ1 : ∑ e, μ e = 1 := sum_law hQX.row_sum (sum_sector_pos _ β J ⟨0, zero_mem_sectorX hℓ⟩) t
  have hν1 : ∑ e, ν e = 1 := sum_law hQZ.row_sum (sum_sector_pos _ β J ⟨0, zero_mem_sectorZ hℓ⟩) t
  let P : (Face L → ZMod 2) → Prop := fun e =>
    e + decode ((code L).HZ *ᵥ e) ∉ CSSCode.rowSpace (code L).HX
  let P' : (Face L → ZMod 2) → Prop := fun e =>
    e + decodeZ ((code L).HX *ᵥ e) ∉ CSSCode.rowSpace (code L).HZ
  have hunion : ∑ p : (Face L → ZMod 2) × (Face L → ZMod 2) with
      (code L).LogicalFailure decode decodeZ p.1 p.2, μ p.1 * ν p.2 ≤
      ∑ p : (Face L → ZMod 2) × (Face L → ZMod 2),
        ((if P p.1 then μ p.1 else 0) * ν p.2 + μ p.1 * if P' p.2 then ν p.2 else 0) := by
    rw [sum_filter]
    refine sum_le_sum fun p _ => ?_
    have h1 := mul_nonneg (hμ0 p.1) (hν0 p.2)
    have hiff : (code L).LogicalFailure decode decodeZ p.1 p.2 ↔ P p.1 ∨ P' p.2 := Iff.rfl
    rw [if_congr hiff rfl rfl]
    by_cases h2 : P p.1 <;> by_cases h3 : P' p.2 <;> simp [h2, h3, h1]
  refine hunion.trans ?_
  rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul, hμ1, hν1, mul_one, one_mul]
  rw [← sum_filter, ← sum_filter]
  have h4 := add_le_add hX hZ
  refine h4.trans (le_of_eq ?_)
  ring

/-- **A numerical instance.** On the `10⁴` torus, with `60000` qubits, `exp (-2βJ) = 10⁻³` and
heat-bath rates at most `1`, started from the thermal law conditioned on clusters of fewer
than `9` violated checks and on a trivial class, the decoders fail at time `t` with
probability at most `t / (5 · 10⁹)`. For comparison: a flip without violated checks nearby has a
rate of about `10⁻¹²`, so about `600` such flips are expected up to the time `5 · 10⁹` at which
the bound reaches one. This is an estimate, not a theorem. -/
theorem heatBath_ten_logicalFailure_le {β J : ℝ}
    (hx : Real.exp (-(2 * β * J)) = 1 / 1000) {t : ℝ} (ht : 0 ≤ t) :
    open Classical in
    ∑ p : (Face 10 → ZMod 2) × (Face 10 → ZMod 2) with
        (code 10).LogicalFailure decode decodeZ p.1 p.2,
      law (heatBath (code 10).HZ β J 1) (thermal (code 10).HZ β J) (sectorX 10 9 0) t p.1 *
        law (heatBath (code 10).HX β J 1) (thermal (code 10).HX β J) (sectorZ 10 9 0) t p.2 ≤
      t / (5 * 10 ^ 9) := by
  obtain ⟨h1, h2, h3⟩ := heatBath_spec (code 10).HZ β J zero_le_one
  obtain ⟨h4, h5, h6⟩ := heatBath_spec (code 10).HX β J zero_le_one
  refine (logicalFailure_le (L := 10) (ℓ := 9) (by rw [hx]; norm_num) (by norm_num) (by norm_num)
    (by rw [hx]; norm_num [clusterBound]) h1 h4 h2 h5 h3 h6 ht).trans ?_
  rw [hx]
  norm_num [clusterBound]
  linarith

/-! ### Exponentially long times -/

open Classical in
/-- **Memory time exponential in `L`.** Let `b ≥ 1` with `7 x b < 1` for `x = exp (-2βJ)`.
For each `δ > 0`, on every sufficiently large torus the decoders fail with probability at
most `δ` at all times `t` with `r t ≤ b ^ L`, for all independent single-flip dynamics of the
two error types with rates at most `r` and detailed balance. The start is the thermal law
conditioned on clusters of fewer than `L - 1` violated checks and on a trivial class. -/
theorem exists_forall_logicalFailure_le {β J b : ℝ} (hb : 1 ≤ b)
    (hbx : b * (7 * Real.exp (-(2 * β * J))) < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ {QX QZ : Matrix (Face L → ZMod 2) (Face L → ZMod 2) ℝ}, IsGenerator QX → IsGenerator QZ →
        (∀ e e', thermal (code L).HZ β J e * QX e e' = thermal (code L).HZ β J e' * QX e' e) →
        (∀ e e', thermal (code L).HX β J e * QZ e e' = thermal (code L).HX β J e' * QZ e' e) →
      ∀ {r : ℝ}, IsSingleFlip QX r → IsSingleFlip QZ r → ∀ {t : ℝ}, 0 ≤ t → r * t ≤ b ^ L →
        ∑ p : (Face L → ZMod 2) × (Face L → ZMod 2) with
            (code L).LogicalFailure decode decodeZ p.1 p.2,
          law QX (thermal (code L).HZ β J) (sectorX L (L - 1) 0) t p.1 *
            law QZ (thermal (code L).HX β J) (sectorZ L (L - 1) 0) t p.2 ≤ δ := by
  set x := Real.exp (-(2 * β * J)) with hxdef
  have hx0 : 0 < x := Real.exp_pos _
  set y := 7 * x with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := lt_of_le_of_lt (le_mul_of_one_le_left hy0.le hb) hbx
  have h1y : 0 < 1 - y := by linarith
  set K := 4 / (y ^ 2 * (1 - y)) with hK
  have hK0 : 0 < K := by positivity
  have hlim1 : Filter.Tendsto (fun L : ℕ => K * ((L : ℝ) ^ 4 * y ^ L)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 4 hy0.le hy1).const_mul K
  have hlim2 : Filter.Tendsto (fun L : ℕ => 1536 * K * ((L : ℝ) ^ 8 * (b * y) ^ L))
      Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_pow_const_mul_const_pow_of_lt_one 8 (by positivity) hbx).const_mul (1536 * K)
  obtain ⟨L₁, hL₁⟩ :=
    (hlim1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).exists_forall_of_atTop
  obtain ⟨L₂, hL₂⟩ := (hlim2.eventually_le_const hδ).exists_forall_of_atTop
  refine ⟨max 3 (max L₁ L₂),
    fun L _ hL QX QZ hQX hQZ hbalX hbalZ r hflipX hflipZ t ht hrt => ?_⟩
  have h3 : 3 ≤ L := (le_max_left _ _).trans hL
  have h4 := hL₁ L ((le_max_left _ _).trans ((le_max_right _ _).trans hL))
  have h5 := hL₂ L ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  -- the cluster bound for `ℓ = L - 1`
  have hε : clusterBound L (L - 1) x ≤ K * ((L : ℝ) ^ 4 * y ^ L) := by
    have h6 : (1 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L - 1)
    have h7 : 4 * (L : ℝ) ^ 4 / ((L - 1 : ℕ) : ℝ) ≤ 4 * (L : ℝ) ^ 4 :=
      div_le_self (by positivity) h6
    have h8 : y ^ L = y ^ 2 * y ^ (L - 1 - 1) := by rw [← pow_add]; congr 1; omega
    have h9 : x ≤ 1 := by linarith
    rw [clusterBound, ← hy]
    calc _ ≤ 4 * (L : ℝ) ^ 4 * (1 * y ^ (L - 1 - 1) / (1 - y)) := by gcongr
      _ = _ := by rw [hK, h8]; field_simp
  have hε0 : 0 ≤ clusterBound L (L - 1) x := by rw [clusterBound, ← hy]; positivity
  refine (logicalFailure_le hy1 (by omega) (by omega) (by linarith) hQX hQZ hbalX hbalZ hflipX
    hflipZ ht).trans ?_
  rw [← hxdef]
  have h10 : clusterBound L (L - 1) x / (1 - clusterBound L (L - 1) x) ≤
      2 * (K * ((L : ℝ) ^ 4 * y ^ L)) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc 768 * r * t * (L : ℝ) ^ 4 * (clusterBound L (L - 1) x / (1 - clusterBound L (L - 1) x))
      = 768 * (L : ℝ) ^ 4 * (r * t) * (clusterBound L (L - 1) x /
          (1 - clusterBound L (L - 1) x)) := by ring
    _ ≤ 768 * (L : ℝ) ^ 4 * b ^ L * (2 * (K * ((L : ℝ) ^ 4 * y ^ L))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrt (by positivity)) h10
          (div_nonneg hε0 (by linarith)) (by positivity)
    _ = 1536 * K * ((L : ℝ) ^ 8 * (b * y) ^ L) := by rw [mul_pow]; ring
    _ ≤ δ := h5

open Classical in
/-- **Exponential memory time below `kT = 2J / ln 7`.** With `β = 1 / kT` the condition reads
`ln 7 < 2βJ`. Then there is a growth factor `b > 1` as in
`exists_forall_logicalFailure_le`: on large tori the decoders fail with probability at most
`δ` at all times `t` with `r t ≤ b ^ L`. -/
theorem exists_exponential_memory {β J : ℝ} (hT : Real.log 7 < 2 * β * J) :
    ∃ b : ℝ, 1 < b ∧ ∀ {δ : ℝ}, 0 < δ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ {QX QZ : Matrix (Face L → ZMod 2) (Face L → ZMod 2) ℝ}, IsGenerator QX → IsGenerator QZ →
        (∀ e e', thermal (code L).HZ β J e * QX e e' = thermal (code L).HZ β J e' * QX e' e) →
        (∀ e e', thermal (code L).HX β J e * QZ e e' = thermal (code L).HX β J e' * QZ e' e) →
      ∀ {r : ℝ}, IsSingleFlip QX r → IsSingleFlip QZ r → ∀ {t : ℝ}, 0 ≤ t → r * t ≤ b ^ L →
        ∑ p : (Face L → ZMod 2) × (Face L → ZMod 2) with
            (code L).LogicalFailure decode decodeZ p.1 p.2,
          law QX (thermal (code L).HZ β J) (sectorX L (L - 1) 0) t p.1 *
            law QZ (thermal (code L).HX β J) (sectorZ L (L - 1) 0) t p.2 ≤ δ := by
  have hx : 7 * Real.exp (-(2 * β * J)) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).1 hT
  have h0 : 0 < 7 * Real.exp (-(2 * β * J)) := by positivity
  obtain ⟨b, hb1, hb⟩ := exists_between ((one_lt_div h0).2 hx)
  exact ⟨b, hb1, fun hδ => exists_forall_logicalFailure_le hb1.le ((lt_div_iff₀ h0).1 hb) hδ⟩

end FourDToric

end SKEFTHawking.FaultTolerance
