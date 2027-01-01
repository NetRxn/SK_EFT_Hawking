/-
The two-dimensional Ising model on a torus as a memory for one bit.

Spins `σ : Site L → ZMod 2` sit on the `L × L` torus (`0` is up, `1` is down), every
unequal bond costs the energy `2J`, and single spins flip with rates at most `r` that
satisfy detailed balance. The bit is the background sign of the spin configuration:
remove every cluster of domain walls by flipping the spins it encloses, and read the
sign of the uniform state that remains. This is a memory for one classical bit. The quantum
memory (toric code) is not treated here.

* `sum_subset_binSupp_le`: for `x = exp (-2βJ) ≤ 1` the domain wall contains a given set
  `T` of bonds with probability at most `x ^ |T|`, for every set `T`. Sets `T` that wind
  around the torus need no separate treatment.
* `background_flip`: if every cluster of domain walls has fewer than `ℓ < L` bonds both
  before and after one spin flip, the flip does not change the background sign.
* `ising_wrong_sign_le`: let `3x < 1`. Started from the thermal law conditioned on
  small clusters and on the background sign `d`, the background sign at time `t` is
  wrong with probability at most `2 r t L² ε / (1 - ε)`, where
  `ε = (2L²/ℓ) x (3x)^(ℓ-1) / (1 - 3x)` bounds the thermal weight of states with a
  cluster of at least `ℓ` bonds. The largest value allowed by this theorem is
  `ℓ = L - 1`.
* `exists_forall_ising_memory`: hence the sign survives for times that grow like `b ^ L`
  for every `b ≥ 1` with `3 x b < 1`.
* `heatBath_spec`: a dynamics with all the required properties exists.
  `heatBath_ten_le` evaluates the bound for it on the `10 × 10` torus.

The start is thermal within the sector, not a perfect state. The condition `3x < 1`
comes from counting trails and is sufficient only; it is not the critical point
`x = √2 - 1`. The argument is the standard one for passive memories: Dennis, Kitaev,
Landahl and Preskill, J. Math. Phys. 43, 4452 (2002); Alicki, Horodecki, Horodecki and
Horodecki, Open Syst. Inf. Dyn. 17, 1 (2010); Chesi, Loss, Bravyi and Terhal, New J.
Phys. 12, 025013 (2010). Nothing here is claimed as new.
-/

import SKEFTHawking.ReversibleExit
import SKEFTHawking.FaultTolerance.ClosedSetClusters
import SKEFTHawking.FaultTolerance.ToricCodeThreshold

noncomputable section

namespace SKEFTHawking.FaultTolerance

open Finset Matrix

/-! ### Clusters of an edge set -/

section Clusters

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ρ ι (ZMod 2)}

/-- `C` is a cluster of `F`: a nonempty connected part of `F` without contact to the
rest of `F`. -/
def IsCluster (H : Matrix ρ ι (ZMod 2)) (F C : Finset ι) : Prop :=
  C ⊆ F ∧ C.Nonempty ∧ NoCut (qubitGraph H) C ∧ ∀ e ∈ C, ∀ f ∈ F \ C, ¬(qubitGraph H).Adj e f

open Classical in
/-- The clusters of `F`. -/
def clusters (H : Matrix ρ ι (ZMod 2)) (F : Finset ι) : Finset (Finset ι) :=
  univ.filter (IsCluster H F)

/-- Membership in `clusters`. -/
theorem mem_clusters {F C : Finset ι} : C ∈ clusters H F ↔ IsCluster H F C := by
  simp [clusters]

omit [Fintype ι] in
private theorem noCut_insert {G : SimpleGraph ι} {C : Finset ι} (hC : NoCut G C) {e f : ι}
    (he : e ∈ C) (hadj : G.Adj e f) : NoCut G (insert f C) := by
  intro T hT hTne hne
  by_cases h0 : (T ∩ C).Nonempty
  · by_cases h1 : T ∩ C = C
    · have hCT : C ⊆ T := inter_eq_right.1 h1
      have hfT : f ∉ T := fun h => hne (hT.antisymm (insert_subset h hCT))
      exact ⟨e, hCT he, f, mem_sdiff.2 ⟨mem_insert_self _ _, hfT⟩, hadj⟩
    · obtain ⟨a, ha, u, hu, hau⟩ := hC _ inter_subset_right h0 h1
      obtain ⟨huC, huT⟩ := mem_sdiff.1 hu
      exact ⟨a, (mem_inter.1 ha).1, u, mem_sdiff.2 ⟨mem_insert_of_mem huC, fun h =>
        huT (mem_inter.2 ⟨h, huC⟩)⟩, hau⟩
  · obtain ⟨a, ha⟩ := hTne
    have haC : a ∉ C := fun h => h0 ⟨a, mem_inter.2 ⟨ha, h⟩⟩
    have haf : a = f := (mem_insert.1 (hT ha)).resolve_right haC
    exact ⟨a, ha, e, mem_sdiff.2 ⟨mem_insert_of_mem he, fun h => h0 ⟨e, mem_inter.2 ⟨h, he⟩⟩⟩,
      haf ▸ hadj.symm⟩

/-- Every element of `F` lies in a cluster. -/
theorem exists_cluster_mem {F : Finset ι} {e : ι} (he : e ∈ F) :
    ∃ C ∈ clusters H F, e ∈ C := by
  classical
  have hsing : NoCut (qubitGraph H) {e} := fun T hT hne h =>
    absurd ((subset_singleton_iff.1 hT).resolve_left hne.ne_empty) h
  obtain ⟨C, hC, hmax⟩ := exists_max_image
    (F.powerset.filter fun C => e ∈ C ∧ NoCut (qubitGraph H) C) card
    ⟨{e}, by simp [he, hsing]⟩
  obtain ⟨hCF, heC, hcut⟩ : C ⊆ F ∧ e ∈ C ∧ NoCut (qubitGraph H) C := by simpa using hC
  refine ⟨C, mem_clusters.2 ⟨hCF, ⟨e, heC⟩, hcut, fun a ha f hf hadj => ?_⟩, heC⟩
  obtain ⟨hfF, hfC⟩ := mem_sdiff.1 hf
  have h := hmax (insert f C) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hfF hCF),
    mem_insert_of_mem heC, noCut_insert hcut ha hadj⟩)
  rw [card_insert_of_notMem hfC] at h
  omega

omit [Fintype ι] in
private theorem IsCluster.subset_of_mem {F C C' : Finset ι} (hC : IsCluster H F C)
    (hC' : IsCluster H F C') {e : ι} (he : e ∈ C) (he' : e ∈ C') : C' ⊆ C := by
  by_contra hcon
  obtain ⟨a, ha, u, hu, hau⟩ := hC'.2.2.1 (C' ∩ C) inter_subset_left
    ⟨e, mem_inter.2 ⟨he', he⟩⟩ fun h => hcon (inter_eq_left.1 h)
  obtain ⟨huC', hu⟩ := mem_sdiff.1 hu
  exact hC.2.2.2 a (mem_inter.1 ha).2 u
    (mem_sdiff.2 ⟨hC'.1 huC', fun h => hu (mem_inter.2 ⟨huC', h⟩)⟩) hau

omit [Fintype ι] in
/-- Two clusters with a common element are equal. -/
theorem IsCluster.eq_of_mem {F C C' : Finset ι} (hC : IsCluster H F C)
    (hC' : IsCluster H F C') {e : ι} (he : e ∈ C) (he' : e ∈ C') : C = C' :=
  (hC'.subset_of_mem hC he' he).antisymm (hC.subset_of_mem hC' he he')

omit [Fintype ι] in
/-- An element of `F` that shares a row with a cluster belongs to it. -/
theorem IsCluster.mem_of_row {F C : Finset ι} (hC : IsCluster H F C) {e f : ι} {r : ρ}
    (he : e ∈ F) (hf : f ∈ C) (hre : H r e ≠ 0) (hrf : H r f ≠ 0) : e ∈ C := by
  by_contra h
  exact hC.2.2.2 f hf e (mem_sdiff.2 ⟨he, h⟩) ⟨fun hfe => h (hfe ▸ hf), r, hrf, hre⟩

/-- The clusters of a closed set are closed. -/
theorem IsCluster.undetected {F C : Finset ι} (hF : Undetected H F) (hC : IsCluster H F C) :
    Undetected H C :=
  mulVec_restr_eq_zero hC.1 hC.2.2.2 hF

/-- An edge set is the disjoint union of its clusters, written with indicators. -/
theorem sum_clusters_restr (F : Finset ι) :
    ∑ C ∈ clusters H F, restr C (1 : ι → ZMod 2) = restr F 1 := by
  funext e
  rw [Finset.sum_apply]
  by_cases he : e ∈ F
  · obtain ⟨C, hC, heC⟩ := exists_cluster_mem (H := H) he
    rw [sum_eq_single_of_mem C hC fun D hD hne => ?_]
    · simp [restr, he, heC]
    · exact ite_eq_right fun heD =>
        hne ((mem_clusters.1 hD).eq_of_mem (mem_clusters.1 hC) heD heC)
  · have h0 : ∑ C ∈ clusters H F, restr C (1 : ι → ZMod 2) e = 0 :=
      sum_eq_zero fun C hC => ite_eq_right fun h => he ((mem_clusters.1 hC).1 h)
    exact h0.trans (ite_eq_right he).symm

end Clusters

/-! ### Domain walls contain a given set with small probability -/

section Peierls

/-- The value `1` or `-1` of a spin. -/
def spin (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

/-- Adding binary values multiplies spins. -/
theorem spin_add (a b : ZMod 2) : spin (a + b) = spin a * spin b := by
  have h : ∀ a b : ZMod 2, (a = 0 ∧ b = 0 ∧ a + b = 0) ∨ (a = 0 ∧ b ≠ 0 ∧ a + b ≠ 0) ∨
    (a ≠ 0 ∧ b = 0 ∧ a + b ≠ 0) ∨ (a ≠ 0 ∧ b ≠ 0 ∧ a + b = 0) := by decide
  unfold spin
  obtain ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ := h a b <;>
    simp [h1, h2, h3]

private theorem spin_le_one (a : ZMod 2) : |spin a| ≤ 1 := by
  unfold spin; split_ifs <;> simp

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Fintype V]

omit [DecidableEq ι] in
private theorem pow_binSupp_eq (v : ι → ZMod 2) (x : ℝ) :
    x ^ (binSupp v).card = ∏ e, ((1 - x) / 2 * spin (v e) + (1 + x) / 2) := by
  rw [binSupp, ← prod_const, prod_filter]
  refine prod_congr rfl fun e _ => ?_
  by_cases h : v e = 0
  · simp only [h, spin, ne_eq, not_true_eq_false, ite_true, ite_false]; ring
  · simp only [h, spin, ne_eq, not_false_eq_true, ite_true, ite_false]; ring

private theorem sum_mul_nonneg {f : V → ℝ} (hf : ∀ σ τ, f (σ + τ) = f σ * f τ) :
    0 ≤ ∑ σ, f σ := by
  by_contra hneg
  push Not at hneg
  have h1 : (∑ σ, f σ) * ∑ σ, f σ = Fintype.card V * ∑ σ, f σ := by
    rw [sum_mul_sum]
    calc ∑ σ, ∑ τ, f σ * f τ = ∑ σ : V, ∑ τ, f τ := by
          refine sum_congr rfl fun σ _ => ?_
          simp_rw [← hf]
          exact Fintype.sum_equiv (Equiv.addLeft σ) _ _ fun _ => rfl
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have h2 : 0 < (∑ σ, f σ) * ∑ σ, f σ := mul_pos_of_neg_of_neg hneg hneg
  have h3 : (Fintype.card V : ℝ) * ∑ σ, f σ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg.le
  linarith

/-- **Twisting lowers the partition sum.** For an additive map `δ` into binary vectors and
`0 ≤ x ≤ 1`, adding a fixed vector `c` to all `δ σ` does not increase `∑ σ, x ^ |δ σ|`. -/
theorem sum_pow_twisted_le (δ : V →+ (ι → ZMod 2)) (c : ι → ZMod 2) {x : ℝ} (hx : 0 ≤ x)
    (hx1 : x ≤ 1) :
    ∑ σ, x ^ (binSupp (δ σ + c)).card ≤ ∑ σ, x ^ (binSupp (δ σ)).card := by
  simp_rw [pow_binSupp_eq, prod_add]
  rw [sum_comm, sum_comm (s := (univ : Finset V))]
  refine sum_le_sum fun t _ => ?_
  have hsplit : ∀ v : ι → ZMod 2, (∏ e ∈ t, (1 - x) / 2 * spin (v e)) *
      ∏ _e ∈ univ \ t, (1 + x) / 2 =
      ((∏ _e ∈ t, (1 - x) / 2) * ∏ _e ∈ univ \ t, (1 + x) / 2) * ∏ e ∈ t, spin (v e) :=
    fun v => by rw [prod_mul_distrib]; ring
  simp_rw [hsplit, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (prod_nonneg fun _ _ => by linarith)
    (prod_nonneg fun _ _ => by linarith))
  have h1 : ∀ σ, ∏ e ∈ t, spin ((δ σ + c) e) = (∏ e ∈ t, spin (δ σ e)) * ∏ e ∈ t, spin (c e) :=
    fun σ => by rw [← prod_mul_distrib]; exact prod_congr rfl fun e _ => spin_add _ _
  simp_rw [h1, ← sum_mul]
  have h2 : 0 ≤ ∑ σ, ∏ e ∈ t, spin (δ σ e) := sum_mul_nonneg fun σ τ => by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun e _ => by rw [map_add, Pi.add_apply, spin_add]
  have h3 : ∏ e ∈ t, spin (c e) ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun e _ => spin_le_one _
  exact mul_le_of_le_one_right h2 h3

/-- **Peierls bound for any set.** With weights `x ^ |δ σ|`, `0 ≤ x ≤ 1`, the support of
`δ σ` contains the set `T` with probability at most `x ^ |T|`. -/
theorem sum_subset_binSupp_le (δ : V →+ (ι → ZMod 2)) (T : Finset ι) {x : ℝ} (hx : 0 ≤ x)
    (hx1 : x ≤ 1) :
    ∑ σ with T ⊆ binSupp (δ σ), x ^ (binSupp (δ σ)).card ≤
      x ^ T.card * ∑ σ, x ^ (binSupp (δ σ)).card := by
  have h1 : ∀ σ ∈ univ.filter (fun σ => T ⊆ binSupp (δ σ)),
      x ^ (binSupp (δ σ)).card = x ^ T.card * x ^ (binSupp (δ σ + restr T 1)).card := by
    intro σ hσ
    have hT : T ⊆ binSupp (δ σ) := (mem_filter.1 hσ).2
    have h2 : binSupp (δ σ + restr T 1) = binSupp (δ σ) \ T := by
      ext e
      have h3 : ∀ u : ZMod 2, u ≠ 0 → u + 1 = 0 := by decide
      by_cases he : e ∈ T
      · simp [restr, he, h3 _ (mem_binSupp.1 (hT he))]
      · simp [restr, he]
    rw [h2, ← pow_add, add_comm, card_sdiff_add_card_eq_card hT]
  rw [sum_congr rfl h1, ← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (sum_pow_twisted_le δ (restr T 1) hx hx1))
    (pow_nonneg hx _)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => pow_nonneg hx _

end Peierls

namespace IsingTorus

open ToricCode

variable {L : ℕ}

/-! ### Domain walls on the torus -/

/-- Spin configurations: `0` is up, `1` is down. -/
abbrev Spins (L : ℕ) := Site L → ZMod 2

/-- The second site of the bond that is dual to the edge `e`; the first one is `e.1`. -/
def nbr (e : Edge L) : Site L := if e.2 then (e.1.1 - 1, e.1.2) else (e.1.1, e.1.2 - 1)

/-- The domain wall as a binary vector: `1` on the bonds with unequal spins. -/
def wallVec : Spins L →+ (Edge L → ZMod 2) where
  toFun σ e := σ e.1 + σ (nbr e)
  map_zero' := by funext e; simp
  map_add' σ τ := by funext e; simp only [Pi.add_apply]; ring

/-- The value of the domain wall on a bond is the sum of its two spins. -/
theorem wallVec_apply (σ : Spins L) (e : Edge L) : wallVec σ e = σ e.1 + σ (nbr e) := rfl

/-- The set of unequal bonds, as edges of the dual lattice. -/
def wall [NeZero L] (σ : Spins L) : Finset (Edge L) := binSupp (wallVec σ)

/-- Membership in the domain wall. -/
theorem mem_wall [NeZero L] {σ : Spins L} {e : Edge L} : e ∈ wall σ ↔ wallVec σ e ≠ 0 :=
  mem_binSupp

private theorem restr_binSupp_one {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ZMod 2) :
    restr (binSupp c) 1 = c := by
  rw [← restr_eq_restr_one subset_rfl]
  funext i
  by_cases h : c i = 0 <;> simp [restr, h]

private theorem binSupp_restr_one {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Finset ι) :
    binSupp (restr C (1 : ι → ZMod 2)) = C := by
  ext i; simp [restr]

/-- Domain walls are closed. -/
theorem wall_undetected [NeZero L] (σ : Spins L) : Undetected starMatrix (wall σ) := by
  rw [Undetected, wall, restr_binSupp_one]
  funext s
  rw [starMatrix_mulVec]
  simp only [wallVec_apply, nbr, ite_true, Bool.false_eq_true, ite_false, Pi.zero_apply]
  have h2 : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
  linear_combination h2 (σ s) + h2 (σ (s.1, s.2 - 1)) + h2 (σ (s.1 - 1, s.2)) +
    h2 (σ (s.1 - 1, s.2 - 1))

/-- The second end of an edge; the first one is `e.1`. -/
def snd (e : Edge L) : Site L := if e.2 then (e.1.1, e.1.2 + 1) else (e.1.1 + 1, e.1.2)

private theorem one_ne_zero' (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := by
  have : Fact (1 < L) := ⟨hL⟩
  exact one_ne_zero

/-- For `L ≥ 2` the vertex checks are the incidence matrix of the torus graph. -/
theorem hasEnds (hL : 2 ≤ L) : HasEnds (starMatrix (L := L)) Prod.fst snd := by
  have h1 := one_ne_zero' hL
  constructor
  · rintro ⟨⟨x, y⟩, b⟩
    cases b <;> simp [snd, h1]
  · rintro ⟨u, v⟩ ⟨⟨x, y⟩, b⟩
    have h2 : ∀ p q : ZMod L, (p = q - 1) = (q = p + 1) := fun p q =>
      propext ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
    cases b <;> simp [starMatrix, snd, h2, eq_comm]

private theorem const_of_wallVec_zero [NeZero L] {g : Spins L} (h : wallVec g = 0)
    (s t : Site L) : g s = g t := by
  have h1 : ∀ x y y', g (x, y) = g (x, y') := fun x =>
    const_of_diff_zero (a := fun y => g (x, y)) fun y => by
      simpa [wallVec_apply, nbr] using congrFun h ((x, y), false)
  have h2 : ∀ y x x', g (x, y) = g (x', y) := fun y =>
    const_of_diff_zero (a := fun x => g (x, y)) fun x => by
      simpa [wallVec_apply, nbr] using congrFun h ((x, y), true)
  exact (h1 s.1 s.2 t.2).trans (h2 t.2 s.1 t.1)

/-! ### Filling a small closed set -/

/-- The columns crossed by horizontal edges of `C`. -/
def cols (C : Finset (Edge L)) : Finset (ZMod L) := (C.filter fun e => e.2 = false).image (·.1.1)

private theorem mem_cols {C : Finset (Edge L)} {x y : ZMod L} (h : ((x, y), false) ∈ C) :
    x ∈ cols C :=
  mem_image.2 ⟨((x, y), false), mem_filter.2 ⟨h, rfl⟩, rfl⟩

private theorem exists_wallVec_eq [NeZero L] {C : Finset (Edge L)}
    (hC : Undetected starMatrix C) (hlt : C.card < L) : ∃ f : Spins L, wallVec f = restr C 1 := by
  have hmem : restr C (1 : Edge L → ZMod 2) ∈ CSSCode.rowSpace (faceMatrix (L := L)) := by
    by_contra h
    have := le_card_of_star hC h
    rw [binSupp_restr_one] at this
    omega
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hmem
  refine ⟨f, ?_⟩
  rw [← hf]
  funext ⟨a, b⟩
  obtain ⟨h1, h2⟩ := sum_smul_faceMatrix f a
  cases b
  · exact h1.symm
  · exact h2.symm

/-- **Filling.** A closed set of fewer than `L` edges is the domain wall of a spin
configuration that is up on every column the set does not cross. -/
theorem exists_filling [NeZero L] {C : Finset (Edge L)} (hC : Undetected starMatrix C)
    (hlt : C.card < L) :
    ∃ τ : Spins L, wallVec τ = restr C 1 ∧ ∀ x ∉ cols C, ∀ y, τ (x, y) = 0 := by
  obtain ⟨f, hf⟩ := exists_wallVec_eq hC hlt
  -- a row without crossing
  obtain ⟨y₀, -, hy₀⟩ : ∃ y ∈ (univ : Finset (ZMod L)), y ∉ C.image (·.1.2) := by
    refine exists_mem_notMem_of_card_lt_card ?_
    rw [card_univ, ZMod.card]
    exact card_image_le.trans_lt hlt
  have hrow : ∀ x x', f (x, y₀) = f (x', y₀) :=
    const_of_diff_zero (a := fun x => f (x, y₀)) fun x => by
      have h1 := congrFun hf ((x, y₀), true)
      have h2 : ((x, y₀), true) ∉ C := fun h => hy₀ (mem_image.2 ⟨_, h, rfl⟩)
      simpa [wallVec_apply, nbr, restr, h2] using h1
  refine ⟨f + fun _ => f (0, y₀), ?_, fun x hx y => ?_⟩
  · rw [map_add, hf]
    funext e
    rw [Pi.add_apply, wallVec_apply, CharTwo.add_self_eq_zero, add_zero]
  · have hcol : f (x, y) = f (x, y₀) :=
      const_of_diff_zero (a := fun y => f (x, y)) (fun y => by
        have h1 := congrFun hf ((x, y), false)
        have h2 : ((x, y), false) ∉ C := fun h => hx (mem_cols h)
        simpa [wallVec_apply, nbr, restr, h2] using h1) y y₀
    rw [Pi.add_apply, hcol, hrow x 0, CharTwo.add_self_eq_zero]

/-- A closed set of fewer than `L` edges crosses every column an even number of times, so
it crosses at most half as many columns as it has edges. -/
theorem two_mul_card_cols_le [NeZero L] {C : Finset (Edge L)} (hC : Undetected starMatrix C)
    (hlt : C.card < L) : 2 * (cols C).card ≤ C.card := by
  obtain ⟨f, hf⟩ := exists_wallVec_eq hC hlt
  refine le_trans (mul_card_image_le_card _ _ fun x hx => ?_) (card_filter_le C _)
  obtain ⟨⟨⟨x', y⟩, b⟩, he, rfl⟩ := mem_image.1 hx
  obtain ⟨heC, hb⟩ := mem_filter.1 he
  simp only at hb
  subst hb
  by_contra hcon
  -- otherwise this is the only crossing of the column
  have huniq : ∀ y', ((x', y'), false) ∈ C → y' = y := fun y' hy' => by
    have h1 : ∀ e ∈ (C.filter fun e => e.2 = false).filter fun e => e.1.1 = x',
        ∀ e' ∈ (C.filter fun e => e.2 = false).filter fun e => e.1.1 = x', e = e' :=
      card_le_one.1 (by simpa using Nat.lt_succ_iff.1 (not_le.1 hcon))
    have h2 := h1 ((x', y'), false) (by simp [hy']) ((x', y), false) (by simp [heC])
    simpa using h2
  have hsum : ∑ y', restr C (1 : Edge L → ZMod 2) ((x', y'), false) = 0 := by
    rw [← hf]
    simp only [wallVec_apply, nbr, Bool.false_eq_true, ite_false, sum_add_distrib]
    rw [sum_shift (fun y => f (x', y)), CharTwo.add_self_eq_zero]
  have hone : ∑ y', restr C (1 : Edge L → ZMod 2) ((x', y'), false) =
      restr C 1 ((x', y), false) :=
    sum_eq_single_of_mem y (mem_univ y) fun y' _ hne => ite_eq_right fun h => hne (huniq y' h)
  rw [hone] at hsum
  simp [restr, heC] at hsum

open Classical in
/-- The spins enclosed by a small closed set: the configuration of `exists_filling`. If no such
configuration exists the value is zero. For a large set that crosses every column the configuration
is not unique and one is chosen. Only sets with fewer than `L` edges are used. -/
def filling [NeZero L] (C : Finset (Edge L)) : Spins L :=
  if h : ∃ τ : Spins L, wallVec τ = restr C 1 ∧ ∀ x ∉ cols C, ∀ y, τ (x, y) = 0 then h.choose
  else 0

private theorem filling_spec [NeZero L] {C : Finset (Edge L)} (hC : Undetected starMatrix C)
    (hlt : C.card < L) :
    wallVec (filling C) = restr C 1 ∧ ∀ x ∉ cols C, ∀ y, filling C (x, y) = 0 := by
  have h := exists_filling hC hlt
  rw [filling, dite_eq_left h]
  exact h.choose_spec

/-! ### The background sign -/

/-- Every connected closed part of the domain wall has fewer than `ℓ` edges. -/
def Small [NeZero L] (ℓ : ℕ) (σ : Spins L) : Prop :=
  ∀ T ⊆ wall σ, Undetected starMatrix T → NoCut (qubitGraph starMatrix) T → T.card < ℓ

/-- The background sign: the spin at the origin after the spins enclosed by each cluster
of the domain wall have been flipped. `background_eq` shows that every other site gives
the same value when all clusters are small. On states with large clusters the value is a
convention. -/
def background [NeZero L] (σ : Spins L) : ZMod 2 :=
  σ 0 + ∑ C ∈ clusters starMatrix (wall σ), filling C 0

private theorem Small.cluster [NeZero L] {ℓ : ℕ} {σ : Spins L} (h : Small ℓ σ)
    {C : Finset (Edge L)} (hC : C ∈ clusters starMatrix (wall σ)) :
    Undetected starMatrix C ∧ C.card < ℓ := by
  have hC := mem_clusters.1 hC
  have h1 := hC.undetected (wall_undetected σ)
  exact ⟨h1, h C hC.1 h1 hC.2.2.1⟩

/-- **The background sign is well defined.** If all clusters have fewer than `L` edges,
flipping the spins enclosed by each cluster leaves a uniform state, whose sign is
`background σ`. -/
theorem background_eq [NeZero L] {ℓ : ℕ} (hℓ : ℓ ≤ L) {σ : Spins L} (h : Small ℓ σ)
    (s : Site L) : σ s + ∑ C ∈ clusters starMatrix (wall σ), filling C s = background σ := by
  have h0 : wallVec (σ + ∑ C ∈ clusters starMatrix (wall σ), filling C) = 0 := by
    rw [map_add, map_sum, sum_congr rfl fun C hC =>
      (filling_spec (h.cluster hC).1 ((h.cluster hC).2.trans_le hℓ)).1, sum_clusters_restr, wall,
      restr_binSupp_one]
    funext e
    exact CharTwo.add_self_eq_zero _
  have h1 := const_of_wallVec_zero h0 s 0
  rw [background]
  simpa only [Pi.add_apply, Finset.sum_apply] using h1

/-- The configuration with the spin at `s` flipped. -/
def flip (σ : Spins L) (s : Site L) : Spins L := σ + Pi.single s 1

/-- The four bonds of the site `s`. -/
private def plaq (s : Site L) : Finset (Edge L) :=
  {(s, false), ((s.1, s.2 + 1), false), (s, true), ((s.1 + 1, s.2), true)}

private theorem wallVec_single_of_notMem {s : Site L} {e : Edge L} (he : e ∉ plaq s) :
    wallVec (Pi.single s 1 : Spins L) e = 0 := by
  obtain ⟨⟨x, y⟩, b⟩ := e
  obtain ⟨u, v⟩ := s
  simp only [plaq, mem_insert, mem_singleton, Prod.mk.injEq, not_or] at he
  rw [wallVec_apply, Pi.single_apply, Pi.single_apply]
  cases b
  · have h1 : ¬((x, y) : Site L) = (u, v) := fun h => he.1 ⟨Prod.mk.inj h, rfl⟩
    have h2 : ¬nbr (((x, y), false) : Edge L) = (u, v) := fun h => by
      obtain ⟨h3, h4⟩ := Prod.mk.inj (by simpa [nbr] using h : ((x, y - 1) : Site L) = (u, v))
      exact he.2.1 ⟨⟨h3, by rw [← h4]; ring⟩, rfl⟩
    simp [h1, h2]
  · have h1 : ¬((x, y) : Site L) = (u, v) := fun h => he.2.2.1 ⟨Prod.mk.inj h, rfl⟩
    have h2 : ¬nbr (((x, y), true) : Edge L) = (u, v) := fun h => by
      obtain ⟨h3, h4⟩ := Prod.mk.inj (by simpa [nbr] using h : ((x - 1, y) : Site L) = (u, v))
      exact he.2.2.2 ⟨⟨by rw [← h3]; ring, h4⟩, rfl⟩
    simp [h1, h2]

private theorem wallVec_single_of_mem (hL : 2 ≤ L) {s : Site L} {e : Edge L} (he : e ∈ plaq s) :
    wallVec (Pi.single s 1 : Spins L) e = 1 := by
  have h1 := one_ne_zero' hL
  obtain ⟨u, v⟩ := s
  simp only [plaq, mem_insert, mem_singleton] at he
  rw [wallVec_apply, Pi.single_apply, Pi.single_apply]
  obtain rfl | rfl | rfl | rfl := he <;> simp [nbr, h1]

private theorem mem_wall_flip_of_notMem [NeZero L] {σ : Spins L} {s : Site L} {e : Edge L}
    (he : e ∉ plaq s) : e ∈ wall (flip σ s) ↔ e ∈ wall σ := by
  rw [mem_wall, mem_wall, flip, map_add, Pi.add_apply, wallVec_single_of_notMem he, add_zero]

private theorem mem_wall_flip_of_mem [NeZero L] (hL : 2 ≤ L) {σ : Spins L} {s : Site L}
    {e : Edge L} (he : e ∈ plaq s) : e ∈ wall (flip σ s) ↔ e ∉ wall σ := by
  rw [mem_wall, mem_wall, flip, map_add, Pi.add_apply, wallVec_single_of_mem hL he]
  generalize wallVec σ e = a
  revert a; decide

private theorem flip_flip (σ : Spins L) (s : Site L) : flip (flip σ s) s = σ := by
  rw [flip, flip, add_assoc]
  have : (Pi.single s 1 + Pi.single s 1 : Spins L) = 0 := by
    funext t; exact CharTwo.add_self_eq_zero _
  rw [this, add_zero]

/-- `C` has an edge at the vertex `v`. -/
private def Touches (C : Finset (Edge L)) (v : Site L) : Prop := ∃ e ∈ C, starMatrix v e ≠ 0

/-- A cluster that changes under the flip touches a corner of the plaquette. -/
private theorem touches_of_changed [NeZero L] (hL : 2 ≤ L) {σ : Spins L} {s : Site L}
    {C : Finset (Edge L)} (hC : IsCluster starMatrix (wall σ) C)
    (hC' : ¬IsCluster starMatrix (wall (flip σ s)) C) :
    ∃ v, (∃ f ∈ plaq s, starMatrix v f ≠ 0) ∧ Touches C v := by
  by_contra hcon
  push Not at hcon
  have hno : ∀ v, ∀ f ∈ plaq s, starMatrix v f ≠ 0 → ∀ e ∈ C, starMatrix v e = 0 :=
    fun v f hf hvf e he => by
      by_contra hve
      exact hcon v ⟨f, hf, hvf⟩ ⟨e, he, hve⟩
  have hdisj : ∀ e ∈ C, e ∉ plaq s := fun e he hep => by
    have h1 : starMatrix e.1 e ≠ 0 :=
      ((hasEnds hL).apply_ne_zero_iff (.inl ⟨rfl, rfl⟩)).2 (.inl rfl)
    exact h1 (hno _ e hep h1 e he)
  refine hC' ⟨fun e he => (mem_wall_flip_of_notMem (hdisj e he)).2 (hC.1 he), hC.2.1, hC.2.2.1,
    fun e he f hf hadj => ?_⟩
  obtain ⟨hf, hfC⟩ := mem_sdiff.1 hf
  by_cases hfp : f ∈ plaq s
  · obtain ⟨-, r, hre, hrf⟩ := id hadj
    exact hre (hno r f hfp hrf e he)
  · exact hC.2.2.2 e he f (mem_sdiff.2 ⟨(mem_wall_flip_of_notMem hfp).1 hf, hfC⟩) hadj

/-- At least two of the four bonds of the site `s` belong to `F`. -/
private def TwoBonds (F : Finset (Edge L)) (s : Site L) : Prop :=
  ((s, false) ∈ F ∧ ((s.1, s.2 + 1), false) ∈ F) ∨ ((s, false) ∈ F ∧ (s, true) ∈ F) ∨
  ((s, false) ∈ F ∧ ((s.1 + 1, s.2), true) ∈ F) ∨
  (((s.1, s.2 + 1), false) ∈ F ∧ (s, true) ∈ F) ∨
  (((s.1, s.2 + 1), false) ∈ F ∧ ((s.1 + 1, s.2), true) ∈ F) ∨
  ((s, true) ∈ F ∧ ((s.1 + 1, s.2), true) ∈ F)

/-- If two of the four bonds of `s` are walls, two corners of the plaquette meet every
cluster that touches it. -/
private theorem exists_two_corners (hL : 2 ≤ L) {F : Finset (Edge L)} {s : Site L}
    (h2 : TwoBonds F s) :
    ∃ v w, ∀ C, IsCluster starMatrix F C →
      (∃ z, (∃ f ∈ plaq s, starMatrix z f ≠ 0) ∧ Touches C z) → Touches C v ∨ Touches C w := by
  have hH := hasEnds hL
  -- a wall bond passes the contact on from one end to the other
  have key : ∀ {e : Edge L} {p q : Site L}, Joins Prod.fst snd e p q → e ∈ F →
      ∀ C, IsCluster starMatrix F C → (Touches C p ↔ Touches C q) := by
    intro e p q hj he C hC
    have hp := (hH.apply_ne_zero_iff hj (r := p)).2 (.inl rfl)
    have hq := (hH.apply_ne_zero_iff hj (r := q)).2 (.inr rfl)
    exact ⟨fun ⟨f, hf, hpf⟩ => ⟨e, hC.mem_of_row he hf hp hpf, hq⟩,
      fun ⟨f, hf, hqf⟩ => ⟨e, hC.mem_of_row he hf hq hqf, hp⟩⟩
  obtain ⟨u, v⟩ := s
  have j1 : Joins Prod.fst snd (((u, v), false) : Edge L) (u, v) (u + 1, v) := .inl ⟨rfl, rfl⟩
  have j2 : Joins Prod.fst snd (((u, v + 1), false) : Edge L) (u, v + 1) (u + 1, v + 1) :=
    .inl ⟨rfl, rfl⟩
  have j3 : Joins Prod.fst snd (((u, v), true) : Edge L) (u, v) (u, v + 1) := .inl ⟨rfl, rfl⟩
  have j4 : Joins Prod.fst snd (((u + 1, v), true) : Edge L) (u + 1, v) (u + 1, v + 1) :=
    .inl ⟨rfl, rfl⟩
  have hcorner : ∀ C : Finset (Edge L),
      (∃ z, (∃ f ∈ plaq (u, v), starMatrix z f ≠ 0) ∧ Touches C z) →
      Touches C (u, v) ∨ Touches C (u + 1, v) ∨ Touches C (u, v + 1) ∨
        Touches C (u + 1, v + 1) := by
    rintro C ⟨z, ⟨f, hf, hz⟩, ht⟩
    simp only [plaq, mem_insert, mem_singleton] at hf
    obtain rfl | rfl | rfl | rfl := hf
    · obtain rfl | rfl := (hH.apply_ne_zero_iff j1).1 hz <;> tauto
    · obtain rfl | rfl := (hH.apply_ne_zero_iff j2).1 hz <;> tauto
    · obtain rfl | rfl := (hH.apply_ne_zero_iff j3).1 hz <;> tauto
    · obtain rfl | rfl := (hH.apply_ne_zero_iff j4).1 hz <;> tauto
  obtain ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ := h2
  · refine ⟨(u, v), (u, v + 1), fun C hC ht => ?_⟩
    have := key j1 h C hC; have := key j2 h' C hC; have := hcorner C ht; tauto
  · refine ⟨(u, v), (u + 1, v + 1), fun C hC ht => ?_⟩
    have := key j1 h C hC; have := key j3 h' C hC; have := hcorner C ht; tauto
  · refine ⟨(u, v), (u, v + 1), fun C hC ht => ?_⟩
    have := key j1 h C hC; have := key j4 h' C hC; have := hcorner C ht; tauto
  · refine ⟨(u, v), (u + 1, v), fun C hC ht => ?_⟩
    have := key j2 h C hC; have := key j3 h' C hC; have := hcorner C ht; tauto
  · refine ⟨(u, v), (u, v + 1), fun C hC ht => ?_⟩
    have := key j2 h C hC; have := key j4 h' C hC; have := hcorner C ht; tauto
  · refine ⟨(u, v), (u + 1, v), fun C hC ht => ?_⟩
    have := key j3 h C hC; have := key j4 h' C hC; have := hcorner C ht; tauto

private theorem card_changed_le [NeZero L] (hL : 2 ≤ L) {σ : Spins L} {s : Site L}
    (h2 : TwoBonds (wall σ) s) :
    (clusters starMatrix (wall σ) \ clusters starMatrix (wall (flip σ s))).card ≤ 2 := by
  classical
  obtain ⟨v, w, hvw⟩ := exists_two_corners hL h2
  have hone : ∀ z, ((clusters starMatrix (wall σ)).filter fun C => Touches C z).card ≤ 1 :=
    fun z => card_le_one.2 fun C hC D hD => by
      obtain ⟨hC, e, he, hze⟩ := mem_filter.1 hC
      obtain ⟨hD, f, hf, hzf⟩ := mem_filter.1 hD
      have hC := mem_clusters.1 hC
      have hD := mem_clusters.1 hD
      exact hC.eq_of_mem hD he (hD.mem_of_row (hC.1 he) hf hze hzf)
  refine (card_le_card (t := ((clusters starMatrix (wall σ)).filter fun C => Touches C v) ∪
    (clusters starMatrix (wall σ)).filter fun C => Touches C w) fun C hC => ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add (hone v) (hone w)))
  obtain ⟨hC, hC'⟩ := mem_sdiff.1 hC
  rw [mem_clusters] at hC'
  have h := hvw C (mem_clusters.1 hC) (touches_of_changed hL (mem_clusters.1 hC) hC')
  rw [mem_union, mem_filter, mem_filter]
  tauto

private theorem background_flip_aux [NeZero L] (hL : 2 ≤ L) {ℓ : ℕ} (hℓ : ℓ < L) {σ : Spins L}
    {s : Site L} (h : Small ℓ σ) (h' : Small ℓ (flip σ s)) (h2 : TwoBonds (wall σ) s) :
    background (flip σ s) = background σ := by
  classical
  set A := clusters starMatrix (wall σ) with hA
  set A' := clusters starMatrix (wall (flip σ s)) with hA'
  -- the columns crossed by clusters that change
  let bad : Finset (ZMod L) := insert s.1 ((A \ A').biUnion cols)
  have hcols : ∀ C ∈ A \ A', (cols C).card ≤ (ℓ - 1) / 2 := fun C hC => by
    obtain ⟨h1, h3⟩ := h.cluster (mem_sdiff.1 hC).1
    have := two_mul_card_cols_le h1 (h3.trans hℓ)
    omega
  have hbad : bad.card < (univ : Finset (ZMod L)).card := by
    rw [card_univ, ZMod.card]
    have h1 := card_insert_le s.1 ((A \ A').biUnion cols)
    have h3 := card_biUnion_le_card_mul _ _ _ hcols
    have h4 := Nat.mul_le_mul_right ((ℓ - 1) / 2) (card_changed_le hL h2)
    have h5 : bad.card ≤ 2 * ((ℓ - 1) / 2) + 1 :=
      h1.trans (Nat.add_le_add_right (h3.trans h4) 1)
    omega
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card hbad
  have hxs : x ≠ s.1 := fun h => hx (h ▸ mem_insert_self _ _)
  have hxC : ∀ C ∈ A \ A', x ∉ cols C := fun C hC h =>
    hx (mem_insert_of_mem (mem_biUnion.2 ⟨C, hC, h⟩))
  have hxC' : ∀ C ∈ A' \ A, x ∉ cols C := fun C hC hxC' => by
    obtain ⟨hCA', hCA⟩ := mem_sdiff.1 hC
    obtain ⟨⟨⟨x', y⟩, b⟩, he, rfl⟩ := mem_image.1 hxC'
    obtain ⟨heC, hb⟩ := mem_filter.1 he
    simp only at hb
    subst hb
    by_cases hp : (((x', y), false) : Edge L) ∈ plaq s
    · simp only [plaq, mem_insert, mem_singleton, Prod.mk.injEq, Bool.false_eq_true, and_false,
        or_false, and_true] at hp
      obtain hp | hp := hp
      · exact hxs (congrArg Prod.fst hp)
      · exact hxs hp.1
    · have hC' := mem_clusters.1 hCA'
      obtain ⟨D, hD, heD⟩ := exists_cluster_mem (H := starMatrix)
        ((mem_wall_flip_of_notMem hp).1 (hC'.1 heC))
      have hDA' : D ∉ A' := fun hDA' =>
        hCA ((mem_clusters.1 hDA').eq_of_mem hC' heD heC ▸ hD)
      exact hxC D (mem_sdiff.2 ⟨hD, hDA'⟩) (mem_cols heD)
  have hsum : ∑ C ∈ A, filling C (x, 0) = ∑ C ∈ A ∩ A', filling C (x, 0) :=
    (sum_subset inter_subset_left fun C hC hC' => by
      have hC1 : C ∈ A \ A' := mem_sdiff.2 ⟨hC, fun h => hC' (mem_inter.2 ⟨hC, h⟩)⟩
      obtain ⟨h1, h3⟩ := h.cluster hC
      exact (filling_spec h1 (h3.trans hℓ)).2 x (hxC C hC1) 0).symm
  have hsum' : ∑ C ∈ A', filling C (x, 0) = ∑ C ∈ A ∩ A', filling C (x, 0) :=
    (sum_subset inter_subset_right fun C hC hC' => by
      have hC1 : C ∈ A' \ A := mem_sdiff.2 ⟨hC, fun h => hC' (mem_inter.2 ⟨h, hC⟩)⟩
      obtain ⟨h1, h3⟩ := h'.cluster hC
      exact (filling_spec h1 (h3.trans hℓ)).2 x (hxC' C hC1) 0).symm
  have hσ : flip σ s (x, 0) = σ (x, 0) := by
    have h1 : ¬((x, 0) : Site L) = s := fun h => hxs (congrArg Prod.fst h)
    rw [flip, Pi.add_apply, Pi.single_apply, ite_eq_right h1, add_zero]
  rw [← background_eq hℓ.le h (x, 0), ← background_eq hℓ.le h' (x, 0), ← hA, ← hA', hsum, hsum',
    hσ]

/-- Of four statements, two are true or two are false. -/
private theorem two_of_four {p q m n : Prop}
    (h : ¬((p ∧ q) ∨ (p ∧ m) ∨ (p ∧ n) ∨ (q ∧ m) ∨ (q ∧ n) ∨ (m ∧ n))) :
    (¬p ∧ ¬q) ∨ (¬p ∧ ¬m) ∨ (¬p ∧ ¬n) ∨ (¬q ∧ ¬m) ∨ (¬q ∧ ¬n) ∨ (¬m ∧ ¬n) := by
  by_cases p <;> by_cases q <;> by_cases m <;> by_cases n <;> simp_all

/-- **One flip between small states keeps the sign.** If every cluster of domain walls
has fewer than `ℓ < L` edges before and after the spin at `s` is flipped, the background
sign does not change. -/
theorem background_flip [NeZero L] {ℓ : ℕ} (hℓ : ℓ < L) {σ : Spins L} {s : Site L}
    (h : Small ℓ σ) (h' : Small ℓ (flip σ s)) : background (flip σ s) = background σ := by
  have hL : 2 ≤ L := by
    have h1 := h ∅ (empty_subset _) (undetected_iff_sum.2 fun r => by simp)
      fun T hT hne _ => absurd (subset_empty.1 hT) hne.ne_empty
    rw [card_empty] at h1
    omega
  by_cases h2 : TwoBonds (wall σ) s
  · exact background_flip_aux hL hℓ h h' h2
  · have h3 : TwoBonds (wall (flip σ s)) s := by
      have m1 := mem_wall_flip_of_mem hL (σ := σ) (s := s) (e := (s, false)) (by simp [plaq])
      have m2 := mem_wall_flip_of_mem hL (σ := σ) (s := s) (e := ((s.1, s.2 + 1), false))
        (by simp [plaq])
      have m3 := mem_wall_flip_of_mem hL (σ := σ) (s := s) (e := (s, true)) (by simp [plaq])
      have m4 := mem_wall_flip_of_mem hL (σ := σ) (s := s) (e := ((s.1 + 1, s.2), true))
        (by simp [plaq])
      unfold TwoBonds at h2 ⊢
      rw [m1, m2, m3, m4]
      exact two_of_four h2
    have h4 := background_flip_aux hL hℓ h' (by rwa [flip_flip]) h3
    rw [flip_flip] at h4
    exact h4.symm

/-! ### The thermal law -/

/-- The energy of the Ising model: `-J` for an equal and `J` for an unequal bond. -/
def energy [NeZero L] (J : ℝ) (σ : Spins L) : ℝ :=
  -J * ∑ e : Edge L, spin (σ e.1) * spin (σ (nbr e))

/-- The thermal law at inverse temperature `β`. -/
def gibbs [NeZero L] (β J : ℝ) (σ : Spins L) : ℝ :=
  Real.exp (-β * energy J σ) / ∑ τ : Spins L, Real.exp (-β * energy J τ)

/-- The energy is `2J` per unequal bond, up to a constant. -/
theorem energy_eq [NeZero L] (J : ℝ) (σ : Spins L) :
    energy J σ = -J * Fintype.card (Edge L) + 2 * J * (wall σ).card := by
  have h1 : ∀ e : Edge L, spin (σ e.1) * spin (σ (nbr e)) =
      1 - 2 * if wallVec σ e ≠ 0 then 1 else 0 := fun e => by
    rw [← spin_add, ← wallVec_apply, spin]
    by_cases h : wallVec σ e = 0
    · simp [h]
    · simp only [h, ite_false, ne_eq, not_false_eq_true, ite_true]; norm_num
  have h2 : ((wall σ).card : ℝ) = ∑ e : Edge L, if wallVec σ e ≠ 0 then 1 else 0 := by
    rw [wall, binSupp, card_filter]; push_cast; rfl
  rw [energy, sum_congr rfl fun e _ => h1 e, sum_sub_distrib, ← mul_sum, ← h2, sum_const,
    card_univ, nsmul_eq_mul]
  ring

/-- The thermal weight is `x ^ |wall|` with `x = exp (-2βJ)`. -/
theorem gibbs_eq [NeZero L] (β J : ℝ) (σ : Spins L) :
    gibbs β J σ = Real.exp (-(2 * β * J)) ^ (wall σ).card /
      ∑ τ : Spins L, Real.exp (-(2 * β * J)) ^ (wall τ).card := by
  have h : ∀ τ : Spins L, Real.exp (-β * energy J τ) =
      Real.exp (β * J * Fintype.card (Edge L)) * Real.exp (-(2 * β * J)) ^ (wall τ).card :=
    fun τ => by
      rw [energy_eq, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1; ring
  rw [gibbs, sum_congr rfl fun τ _ => h τ, h σ, ← mul_sum,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Every state has positive thermal probability. -/
theorem gibbs_pos [NeZero L] (β J : ℝ) (σ : Spins L) : 0 < gibbs β J σ :=
  div_pos (Real.exp_pos _) (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)

/-- The thermal probabilities add up to one. -/
theorem sum_gibbs [NeZero L] (β J : ℝ) : ∑ σ : Spins L, gibbs β J σ = 1 := by
  simp only [gibbs]
  rw [← sum_div]
  exact div_self (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'

open Classical in
/-- The states with a cluster of at least `ℓ` domain-wall edges. -/
def largeStates (L : ℕ) [NeZero L] (ℓ : ℕ) : Finset (Spins L) := univ.filter fun σ => ¬Small ℓ σ

open Classical in
/-- The states with small clusters only and background sign `d`. -/
def sector (L : ℕ) [NeZero L] (ℓ : ℕ) (d : ZMod 2) : Finset (Spins L) :=
  univ.filter fun σ => Small ℓ σ ∧ background σ = d

/-- The bound on the thermal weight of `largeStates`. -/
def clusterBound (L ℓ : ℕ) (x : ℝ) : ℝ :=
  2 * (L : ℝ) ^ 2 / ℓ * (x * (3 * x) ^ (ℓ - 1) / (1 - 3 * x))

/-- **Large clusters are rare in the thermal law.** For `x = exp (-2βJ)` and `3x < 1` the
domain wall has a cluster of at least `ℓ ≥ 1` edges with probability at most
`(2L²/ℓ) x (3x)^(ℓ-1) / (1 - 3x)`. -/
theorem sum_largeStates_le [NeZero L] (hL : 2 ≤ L) {β J : ℝ}
    (hx : 3 * Real.exp (-(2 * β * J)) < 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ σ ∈ largeStates L ℓ, gibbs β J σ ≤ clusterBound L ℓ (Real.exp (-(2 * β * J))) := by
  classical
  have hx0 := (Real.exp_pos (-(2 * β * J))).le
  have h := sum_exists_cluster_le (hasEnds hL) (k := 3) starMatrix_row_card hx0
    (by exact_mod_cast hx) hℓ (p := gibbs β J) (fun σ => (gibbs_pos β J σ).le) (F := wall)
    fun T _ _ => by
      simp_rw [gibbs_eq]
      rw [← sum_div, div_le_iff₀ (sum_pos (fun _ _ => pow_pos (Real.exp_pos _) _) univ_nonempty)]
      exact sum_subset_binSupp_le wallVec T hx0 (by linarith)
  have hcard : (Fintype.card (Edge L) : ℝ) = 2 * (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast; ring
  rw [hcard] at h
  refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) (h.trans (le_of_eq ?_))
  · ext σ
    simp [largeStates, Small]
  · simp [clusterBound]

private theorem wallVec_const [NeZero L] (c : ZMod 2) : wallVec (fun _ => c : Spins L) = 0 := by
  funext e; exact CharTwo.add_self_eq_zero _

/-- The two signs are equally likely among states with small clusters. -/
theorem two_mul_sum_sector [NeZero L] (β J : ℝ) (ℓ : ℕ) (d : ZMod 2) :
    2 * ∑ σ ∈ sector L ℓ d, gibbs β J σ = 1 - ∑ σ ∈ largeStates L ℓ, gibbs β J σ := by
  classical
  have hwall : ∀ σ : Spins L, wall (σ + fun _ => 1) = wall σ := fun σ => by
    rw [wall, map_add, wallVec_const, add_zero, wall]
  have hinv : ∀ σ : Spins L, (σ + fun _ => 1) + (fun _ => 1 : Spins L) = σ := fun σ => by
    funext s
    rw [Pi.add_apply, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hback : ∀ σ : Spins L, background (σ + fun _ => 1) = background σ + 1 := fun σ => by
    rw [background, hwall, background, Pi.add_apply]; ring
  have hsmall : ∀ σ : Spins L, Small ℓ (σ + fun _ => 1) ↔ Small ℓ σ := fun σ => by
    rw [Small, hwall, Small]
  have hswap : ∑ σ ∈ sector L ℓ d, gibbs β J σ = ∑ σ ∈ sector L ℓ (d + 1), gibbs β J σ := by
    refine sum_nbij' (fun σ => σ + fun _ => 1) (fun σ => σ + fun _ => 1) ?_ ?_
      (fun σ _ => hinv σ) (fun σ _ => hinv σ) fun σ _ => ?_
    · intro σ hσ
      simp only [sector, mem_filter, mem_univ, true_and] at hσ ⊢
      rw [hsmall, hback, hσ.2]; exact ⟨hσ.1, rfl⟩
    · intro σ hσ
      simp only [sector, mem_filter, mem_univ, true_and] at hσ ⊢
      rw [hsmall, hback, hσ.2, add_assoc, CharTwo.add_self_eq_zero, add_zero]; exact ⟨hσ.1, rfl⟩
    · rw [gibbs_eq, gibbs_eq, hwall]
  have hne : ∀ a d : ZMod 2, a = d + 1 ↔ ¬a = d := by decide
  have h1 := sum_filter_add_sum_filter_not (univ.filter fun σ : Spins L => Small ℓ σ)
    (fun σ => background σ = d) (gibbs β J)
  rw [filter_filter, filter_filter] at h1
  have h2 := sum_filter_add_sum_filter_not univ (fun σ : Spins L => Small ℓ σ) (gibbs β J)
  rw [sum_gibbs, ← h1] at h2
  have h3 : sector L ℓ (d + 1) = univ.filter fun σ => Small ℓ σ ∧ ¬background σ = d := by
    ext σ; simp [sector, hne]
  rw [two_mul]
  nth_rw 2 [hswap]
  rw [h3, sector, largeStates]
  linarith

/-! ### The memory -/

open ReversibleExit

/-- Only single spins flip, each at rate at most `r`. -/
structure IsSingleFlip [NeZero L] (Q : Matrix (Spins L) (Spins L) ℝ) (r : ℝ) : Prop where
  /-- Every flip has rate at most `r`. -/
  rate_le : ∀ σ s, Q σ (flip σ s) ≤ r
  /-- Other transitions do not occur. -/
  eq_zero : ∀ σ τ, σ ≠ τ → (∀ s, τ ≠ flip σ s) → Q σ τ = 0

private theorem flip_ne (σ : Spins L) (s : Site L) : σ ≠ flip σ s := fun h => by
  have h1 := congrFun h s
  rw [flip, Pi.add_apply, Pi.single_eq_same] at h1
  exact one_ne_zero (left_eq_add.1 h1)

/-- **The Ising torus keeps the sign of its background.** Let single spins flip with rates
at most `r` and detailed balance for the thermal law, let `3x < 1` for `x = exp (-2βJ)`,
and let `1 ≤ ℓ < L` with `ε = clusterBound L ℓ x < 1`. Started from the thermal law
conditioned on clusters of fewer than `ℓ` edges and background sign `d`, the background
sign at time `t` differs from `d` with probability at most `2 r t L² ε / (1 - ε)`. -/
theorem ising_wrong_sign_le [NeZero L] {β J : ℝ} (hx : 3 * Real.exp (-(2 * β * J)) < 1) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓL : ℓ < L) (hε : clusterBound L ℓ (Real.exp (-(2 * β * J))) < 1)
    {Q : Matrix (Spins L) (Spins L) ℝ} (hQ : IsGenerator Q)
    (hbal : ∀ σ τ, gibbs β J σ * Q σ τ = gibbs β J τ * Q τ σ) {r : ℝ} (hflip : IsSingleFlip Q r)
    (d : ZMod 2) {t : ℝ} (ht : 0 ≤ t) :
    ∑ σ with background σ ≠ d, law Q (gibbs β J) (sector L ℓ d) t σ ≤
      2 * r * t * (L : ℝ) ^ 2 * (clusterBound L ℓ (Real.exp (-(2 * β * J))) /
        (1 - clusterBound L ℓ (Real.exp (-(2 * β * J))))) := by
  classical
  have hL : 2 ≤ L := by omega
  set ε := clusterBound L ℓ (Real.exp (-(2 * β * J))) with hεdef
  have hbad : ∑ σ ∈ largeStates L ℓ, gibbs β J σ ≤ ε := sum_largeStates_le hL hx hℓ
  have hbad0 : 0 ≤ ∑ σ ∈ largeStates L ℓ, gibbs β J σ :=
    sum_nonneg fun σ _ => (gibbs_pos β J σ).le
  have hG := two_mul_sum_sector (L := L) β J ℓ d
  have hr : 0 ≤ r := (hQ.rate_nonneg _ _ (flip_ne 0 0)).trans (hflip.rate_le 0 0)
  have hinj : ∀ σ : Spins L, Function.Injective (flip σ) := fun σ s s' h => by
    have h1 := congrFun (add_left_cancel h) s
    rw [Pi.single_eq_same, Pi.single_apply] at h1
    by_contra hne
    rw [ite_eq_right hne] at h1
    exact one_ne_zero h1
  have h := wrong_readout_le hQ (fun σ => (gibbs_pos β J σ).le) hbal (G := sector L ℓ d)
    (B := largeStates L ℓ) (by linarith) (R := (L : ℝ) ^ 2 * r) (D := background) (d := d)
    (by
      intro σ hσ τ hτ hτ'
      simp only [sector, largeStates, mem_filter, mem_univ, true_and, not_and, not_not]
        at hσ hτ hτ'
      refine hflip.eq_zero σ τ (fun h => hτ (h ▸ hσ.1) (h ▸ hσ.2)) fun s hs => hτ hτ' ?_
      subst hs
      exact (background_flip hℓL hσ.1 hτ').trans hσ.2)
    (by positivity)
    (by
      intro τ _ hτ
      have hne : ∀ σ ∈ sector L ℓ d, τ ≠ σ := fun σ hσ h => hτ (h ▸ hσ)
      calc ∑ σ ∈ sector L ℓ d, Q τ σ
          = ∑ σ ∈ sector L ℓ d ∩ univ.image (flip τ), Q τ σ :=
            (sum_subset inter_subset_left fun σ hσ hσ' => hflip.eq_zero τ σ (hne σ hσ)
              fun s hs => hσ' (mem_inter.2 ⟨hσ, mem_image.2 ⟨s, mem_univ s, hs.symm⟩⟩)).symm
        _ ≤ ∑ σ ∈ univ.image (flip τ), Q τ σ :=
            sum_le_sum_of_subset_of_nonneg inter_subset_right fun σ hσ _ => by
              obtain ⟨s, -, rfl⟩ := mem_image.1 hσ
              exact hQ.rate_nonneg _ _ (flip_ne τ s)
        _ = ∑ s, Q τ (flip τ s) := sum_image fun s _ s' _ h => hinj τ h
        _ ≤ ∑ _s : Site L, r := sum_le_sum fun s _ => hflip.rate_le τ s
        _ = (L : ℝ) ^ 2 * r := by
            rw [sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
            push_cast; ring)
    (fun σ hσ => (mem_filter.1 hσ).2.2) ht
  refine h.trans ?_
  set b := ∑ σ ∈ largeStates L ℓ, gibbs β J σ with hb
  have hG' : ∑ σ ∈ sector L ℓ d, gibbs β J σ = (1 - b) / 2 := by linarith
  have h1 : b / (1 - b) ≤ ε / (1 - ε) :=
    div_le_div₀ (hbad0.trans hbad) hbad (by linarith) (by linarith)
  have h2 : 1 - b ≠ 0 := by linarith
  calc t * ((L : ℝ) ^ 2 * r * b) / ∑ σ ∈ sector L ℓ d, gibbs β J σ
      = 2 * r * t * (L : ℝ) ^ 2 * (b / (1 - b)) := by rw [hG']; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-! ### A dynamics with these properties -/

open Classical in
/-- Rates of the heat-bath dynamics between different states. -/
private def heatRate [NeZero L] (β J r : ℝ) (σ τ : Spins L) : ℝ :=
  if ∃ s, τ = flip σ s then r * gibbs β J τ / (gibbs β J σ + gibbs β J τ) else 0

/-- Heat-bath dynamics: each spin is flipped with rate `r · π(τ) / (π(σ) + π(τ))`, where
`τ` is the state after the flip. -/
def heatBath (L : ℕ) [NeZero L] (β J r : ℝ) : Matrix (Spins L) (Spins L) ℝ := fun σ τ =>
  if σ = τ then -∑ ρ ∈ univ.erase σ, heatRate β J r σ ρ else heatRate β J r σ τ

/-- The heat-bath dynamics satisfies all hypotheses of `ising_wrong_sign_le`, at every
temperature and for every `r ≥ 0`. -/
theorem heatBath_spec (L : ℕ) [NeZero L] (β J : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IsGenerator (heatBath L β J r) ∧
      (∀ σ τ, gibbs β J σ * heatBath L β J r σ τ = gibbs β J τ * heatBath L β J r τ σ) ∧
      IsSingleFlip (heatBath L β J r) r := by
  classical
  have hp := fun σ : Spins L => gibbs_pos β J σ
  refine ⟨⟨fun σ τ h => ?_, fun σ => ?_⟩, fun σ τ => ?_, ⟨fun σ s => ?_, fun σ τ h hs => ?_⟩⟩
  · rw [heatBath, ite_eq_right h, heatRate]
    split_ifs
    · have := hp σ; have := hp τ; positivity
    · exact le_rfl
  · have h1 : ∑ τ ∈ univ.erase σ, heatBath L β J r σ τ = ∑ τ ∈ univ.erase σ, heatRate β J r σ τ :=
      sum_congr rfl fun τ hτ => ite_eq_right (ne_of_mem_erase hτ).symm
    rw [← add_sum_erase _ _ (mem_univ σ), h1, heatBath, ite_eq_left rfl]
    exact neg_add_cancel _
  · by_cases h : σ = τ
    · rw [h]
    rw [heatBath, heatBath, ite_eq_right h, ite_eq_right (Ne.symm h), heatRate, heatRate]
    have hiff : (∃ s, τ = flip σ s) ↔ ∃ s, σ = flip τ s :=
      ⟨fun ⟨s, hs⟩ => ⟨s, by rw [hs, flip_flip]⟩, fun ⟨s, hs⟩ => ⟨s, by rw [hs, flip_flip]⟩⟩
    by_cases h1 : ∃ s, τ = flip σ s
    · rw [ite_eq_left h1, ite_eq_left (hiff.1 h1), add_comm (gibbs β J τ)]
      ring
    · rw [ite_eq_right h1, ite_eq_right (mt hiff.2 h1), mul_zero, mul_zero]
  · rw [heatBath, ite_eq_right (flip_ne σ s), heatRate, ite_eq_left ⟨s, rfl⟩,
      div_le_iff₀ (add_pos (hp _) (hp _))]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hp _).le) hr
  · rw [heatBath, ite_eq_right h, heatRate]
    exact ite_eq_right fun ⟨s, h'⟩ => hs s h'

/-- **A numerical instance.** On the `10 × 10` torus with `exp (-2βJ) = 1/100` and heat-bath
rates at most `1`, started from the thermal law conditioned on clusters of fewer than `9`
edges and background sign `d`, the background sign at time `t` is wrong with probability
at most `t / (3 · 10¹⁰)`. For comparison: from the uniform state a spin flips at the rate
`x⁴ / (1 + x⁴)`, about `10⁻⁸` for `x = 1/100`, so on `100` spins about `30000` such flips are
expected up to the time `3 · 10¹⁰` at which the bound reaches one. This is an estimate, not a
theorem. -/
theorem heatBath_ten_le {β J : ℝ} (hx : Real.exp (-(2 * β * J)) = 1 / 100) (d : ZMod 2)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ σ with background σ ≠ d, law (heatBath 10 β J 1) (gibbs β J) (sector 10 9 d) t σ ≤
      t / (3 * 10 ^ 10) := by
  obtain ⟨h1, h2, h3⟩ := heatBath_spec 10 β J zero_le_one
  refine (ising_wrong_sign_le (L := 10) (ℓ := 9) (by rw [hx]; norm_num) (by norm_num)
    (by norm_num) (by rw [hx]; norm_num [clusterBound]) h1 h2 h3 d ht).trans ?_
  rw [hx]
  norm_num [clusterBound]
  linarith

/-! ### Exponentially long times -/

/-- **Memory time exponential in `L`.** Let `b ≥ 1` with `3 x b < 1` for `x = exp (-2βJ)`.
For each `δ > 0`, on every sufficiently large torus the background sign is wrong with
probability at most `δ` at all times `t` with `r t ≤ b ^ L`, for every single-flip
dynamics with rates at most `r` and detailed balance. The start is the thermal law
conditioned on clusters of fewer than `L - 1` edges and background sign `d`. -/
theorem exists_forall_ising_memory {β J b : ℝ} (hb : 1 ≤ b)
    (hbx : b * (3 * Real.exp (-(2 * β * J))) < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ {Q : Matrix (Spins L) (Spins L) ℝ}, IsGenerator Q →
        (∀ σ τ, gibbs β J σ * Q σ τ = gibbs β J τ * Q τ σ) →
      ∀ {r : ℝ}, IsSingleFlip Q r → ∀ (d : ZMod 2) {t : ℝ}, 0 ≤ t → r * t ≤ b ^ L →
        ∑ σ with background σ ≠ d, law Q (gibbs β J) (sector L (L - 1) d) t σ ≤ δ := by
  set x := Real.exp (-(2 * β * J)) with hxdef
  have hx0 : 0 < x := Real.exp_pos _
  set y := 3 * x with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := lt_of_le_of_lt (le_mul_of_one_le_left hy0.le hb) hbx
  have h1y : 0 < 1 - y := by linarith
  set K := 2 / (y ^ 2 * (1 - y)) with hK
  have hK0 : 0 < K := by positivity
  have hlim1 : Filter.Tendsto (fun L : ℕ => K * ((L : ℝ) ^ 2 * y ^ L)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 2 hy0.le hy1).const_mul K
  have hlim2 : Filter.Tendsto (fun L : ℕ => 4 * K * ((L : ℝ) ^ 4 * (b * y) ^ L))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 4 (by positivity) hbx).const_mul (4 * K)
  obtain ⟨L₁, hL₁⟩ :=
    (hlim1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).exists_forall_of_atTop
  obtain ⟨L₂, hL₂⟩ := (hlim2.eventually_le_const hδ).exists_forall_of_atTop
  refine ⟨max 3 (max L₁ L₂), fun L _ hL Q hQ hbal r hflip d t ht hrt => ?_⟩
  have h3 : 3 ≤ L := (le_max_left _ _).trans hL
  have h4 := hL₁ L ((le_max_left _ _).trans ((le_max_right _ _).trans hL))
  have h5 := hL₂ L ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  -- the cluster bound for `ℓ = L - 1`
  have hε : clusterBound L (L - 1) x ≤ K * ((L : ℝ) ^ 2 * y ^ L) := by
    have h6 : (1 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L - 1)
    have h7 : 2 * (L : ℝ) ^ 2 / ((L - 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) ^ 2 :=
      div_le_self (by positivity) h6
    have h8 : y ^ L = y ^ 2 * y ^ (L - 1 - 1) := by rw [← pow_add]; congr 1; omega
    have h9 : x ≤ 1 := by linarith
    rw [clusterBound, ← hy]
    calc _ ≤ 2 * (L : ℝ) ^ 2 * (1 * y ^ (L - 1 - 1) / (1 - y)) := by gcongr
      _ = _ := by rw [hK, h8]; field_simp
  have hε0 : 0 ≤ clusterBound L (L - 1) x := by rw [clusterBound, ← hy]; positivity
  refine (ising_wrong_sign_le hy1 (by omega) (by omega) (by linarith) hQ hbal hflip d ht).trans ?_
  rw [← hxdef]
  have h10 : clusterBound L (L - 1) x / (1 - clusterBound L (L - 1) x) ≤
      2 * (K * ((L : ℝ) ^ 2 * y ^ L)) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc 2 * r * t * (L : ℝ) ^ 2 * (clusterBound L (L - 1) x / (1 - clusterBound L (L - 1) x))
      = 2 * (L : ℝ) ^ 2 * (r * t) * (clusterBound L (L - 1) x /
          (1 - clusterBound L (L - 1) x)) := by ring
    _ ≤ 2 * (L : ℝ) ^ 2 * b ^ L * (2 * (K * ((L : ℝ) ^ 2 * y ^ L))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrt (by positivity)) h10
          (div_nonneg hε0 (by linarith)) (by positivity)
    _ = 4 * K * ((L : ℝ) ^ 4 * (b * y) ^ L) := by rw [mul_pow]; ring
    _ ≤ δ := h5

end IsingTorus

end SKEFTHawking.FaultTolerance
