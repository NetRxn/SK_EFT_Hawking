import SKEFTHawking.FaultTolerance.MinimalUndetectedSets

/-!
# Contours in the lattice `ℤᵈ`

Sites are the functions `ι → ℤ` on a finite set `ι` of directions, so `ι = Fin d` gives `ℤᵈ`. The
bond `(x, i)` joins `x` to its neighbour `shift x i 1` in direction `i`. A finite set of bonds is
even (`IsEven`) if it meets every elementary square in an even number of bonds. In dimension two
these sets are the closed contours of the dual lattice, in dimension three the closed surfaces.

With at least two directions:

* `IsEven.existsUnique_interior`: every finite even set `K` is the boundary of exactly one finite
  set of sites, its interior. The proof counts bonds of `K` along a ray (`ray_add_ray`).
* `IsInterior.exists_crossing`: if `x` is in the interior, `K` has a bond on the ray from `x` in a
  given direction, at distance at most `|K| / 2 - 2`.
* `IsInterior.even_card` and `IsInterior.two_mul_card_le`: `|K|` is even, and at least `2 d` if the
  interior is not empty.
* `card_minEven_interior_le`: at most `(m / 2 - 1) 3 ^ (m - 1)` minimal even sets of `m` bonds have
  a given site in their interior, in every dimension `d ≥ 2`. The factor `3 ^ (m - 1)` is the count
  `card_minUndetected_le` of minimal undetected sets for checks of weight four.

This is the geometry of Peierls' argument (Peierls, Proc. Cambridge Philos. Soc. 32 (1936) 477; in
rigorous form Griffiths, Phys. Rev. 136 (1964) A437, and Dobrushin, Theory Probab. Appl. 10 (1965)
193). No novelty is claimed. The count is not sharp.
-/

namespace SKEFTHawking.IsingContour

open Finset FaultTolerance
open scoped symmDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Sites, bonds and even sets -/

/-- The site `x + n eᵢ`. -/
def shift (x : ι → ℤ) (i : ι) (n : ℤ) : ι → ℤ := x + Pi.single i n

omit [Fintype ι] in
/-- The coordinates of `x + n eᵢ`. -/
theorem shift_apply (x : ι → ℤ) (i j : ι) (n : ℤ) :
    shift x i n j = if j = i then x j + n else x j := by
  by_cases h : j = i <;> simp [shift, h]

omit [Fintype ι] in
/-- A shift in direction `i` adds `n` to the coordinate `i`. -/
theorem shift_self (x : ι → ℤ) (i : ι) (n : ℤ) : shift x i n i = x i + n := by
  simp [shift_apply]

omit [Fintype ι] in
/-- A shift in direction `i` keeps the other coordinates. -/
theorem shift_of_ne (x : ι → ℤ) {i j : ι} (h : j ≠ i) (n : ℤ) : shift x i n j = x j := by
  simp [shift_apply, h]

omit [Fintype ι] in
/-- The shift by zero is the identity. -/
theorem shift_zero (x : ι → ℤ) (i : ι) : shift x i 0 = x := by simp [shift]

omit [Fintype ι] in
/-- Shifts in one direction add up. -/
theorem shift_shift (x : ι → ℤ) (i : ι) (m n : ℤ) :
    shift (shift x i m) i n = shift x i (m + n) := by
  simp [shift, add_assoc, Pi.single_add]

omit [Fintype ι] in
/-- Shifts commute. -/
theorem shift_comm (x : ι → ℤ) (i j : ι) (m n : ℤ) :
    shift (shift x i m) j n = shift (shift x j n) i m := by
  simp only [shift]; abel

/-- The bond `(x, i)` joins the sites `x` and `x + eᵢ`. -/
abbrev Bond (ι : Type*) := (ι → ℤ) × ι

/-- The four bonds of the elementary square at `x` in the directions `i` and `j`. -/
def plaq (x : ι → ℤ) (i j : ι) : Finset (Bond ι) :=
  {(x, i), (shift x i 1, j), (shift x j 1, i), (x, j)}

/-- A finite set of bonds is even if it meets every elementary square in an even number of
bonds. -/
def IsEven (K : Finset (Bond ι)) : Prop := ∀ x i j, i ≠ j → Even (K ∩ plaq x i j).card

/-- `K` is the boundary of the finite set `S`: the bonds with exactly one end in `S`. -/
def IsInterior (S : Finset (ι → ℤ)) (K : Finset (Bond ι)) : Prop :=
  ∀ x i, (x, i) ∈ K ↔ ¬(x ∈ S ↔ shift x i 1 ∈ S)

/-- The indicator of `K` modulo two. -/
def ind (K : Finset (Bond ι)) (b : Bond ι) : ZMod 2 := if b ∈ K then 1 else 0

/-- A set is even if its indicator adds up to zero modulo two over every elementary square. -/
theorem isEven_iff {K : Finset (Bond ι)} :
    IsEven K ↔ ∀ x i j, i ≠ j →
      ind K (x, i) + ind K (shift x i 1, j) + ind K (shift x j 1, i) + ind K (x, j) = 0 := by
  refine forall_congr' fun x => forall_congr' fun i => forall_congr' fun j =>
    forall_congr' fun hij => ?_
  have hx (k : ι) : x ≠ shift x k 1 := fun h => by
    have := congrFun h k
    rw [shift_self] at this
    omega
  have h1 : (x, i) ∉ ({(shift x i 1, j), (shift x j 1, i), (x, j)} : Finset (Bond ι)) := by
    simp [hij, hx]
  have h2 : (shift x i 1, j) ∉ ({(shift x j 1, i), (x, j)} : Finset (Bond ι)) := by
    simp [hij.symm, (hx i).symm]
  have h3 : (shift x j 1, i) ∉ ({(x, j)} : Finset (Bond ι)) := by simp [hij]
  have h : ((K ∩ plaq x i j).card : ZMod 2) = ∑ b ∈ plaq x i j, ind K b := by
    rw [inter_comm, ← filter_mem_eq_inter, card_filter, Nat.cast_sum]
    exact sum_congr rfl fun b _ => by simp [ind]
  rw [← ZMod.natCast_eq_zero_iff_even, h, plaq, sum_insert h1, sum_insert h2, sum_insert h3,
    sum_singleton]
  simp only [add_assoc]

/-- A boundary is even. -/
theorem IsInterior.isEven {S : Finset (ι → ℤ)} {K : Finset (Bond ι)} (h : IsInterior S K) :
    IsEven K := by
  refine isEven_iff.2 fun x i j _ => ?_
  have hm (y : ι → ℤ) (k : ι) : ind K (y, k) =
      (if y ∈ S then 1 else 0) + if shift y k 1 ∈ S then 1 else 0 := by
    unfold ind
    by_cases h1 : y ∈ S <;> by_cases h2 : shift y k 1 ∈ S <;> simp [h y k, h1, h2]
    decide
  rw [hm, hm, hm, hm, shift_comm x j i]
  generalize (if x ∈ S then (1 : ZMod 2) else 0) = p
  generalize (if shift x i 1 ∈ S then (1 : ZMod 2) else 0) = q
  generalize (if shift x j 1 ∈ S then (1 : ZMod 2) else 0) = r
  generalize (if shift (shift x i 1) j 1 ∈ S then (1 : ZMod 2) else 0) = s
  revert p q r s; decide

/-- Symmetric differences of interiors belong to symmetric differences of boundaries. -/
theorem IsInterior.symmDiff {S S' : Finset (ι → ℤ)} {K K' : Finset (Bond ι)}
    (h : IsInterior S K) (h' : IsInterior S' K') : IsInterior (S ∆ S') (K ∆ K') := by
  intro x i
  simp only [mem_symmDiff, h x i, h' x i]
  tauto

/-! ### Parity along a ray -/

/-- The number modulo two of the bonds `(x + k eₐ, a)` with `k ≥ 0` that belong to `K`. -/
def ray (a : ι) (K : Finset (Bond ι)) (x : ι → ℤ) : ZMod 2 :=
  ∑ b ∈ K, if b.2 = a ∧ x a ≤ b.1 a ∧ ∀ j, j ≠ a → b.1 j = x j then 1 else 0

/-- Split off the first bond of the ray. -/
theorem ray_step (a : ι) (K : Finset (Bond ι)) (x : ι → ℤ) :
    ray a K x = ind K (x, a) + ray a K (shift x a 1) := by
  have h : ind K (x, a) = ∑ b ∈ K, if b = (x, a) then 1 else 0 := by
    rw [sum_ite_eq' K (x, a)]; rfl
  rw [h, ray, ray, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  have h1 : b = (x, a) ↔ b.2 = a ∧ b.1 a = x a ∧ ∀ j, j ≠ a → b.1 j = x j := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h1, h2, h3⟩
      refine Prod.ext (funext fun j => ?_) h1
      by_cases hj : j = a
      · rw [hj, h2]
      · exact h3 j hj
  have h2 : (∀ j, j ≠ a → b.1 j = shift x a 1 j) ↔ ∀ j, j ≠ a → b.1 j = x j :=
    forall_congr' fun j => forall_congr' fun hj => by rw [shift_of_ne x hj]
  simp only [h1, h2, shift_self]
  by_cases hp : b.2 = a ∧ ∀ j, j ≠ a → b.1 j = x j
  · obtain ⟨hp1, hp2⟩ := hp
    rcases lt_trichotomy (b.1 a) (x a) with hlt | heq | hgt
    · rw [ite_eq_right fun h => hlt.not_ge h.2.1, ite_eq_right fun h => hlt.ne h.2.1,
        ite_eq_right fun h => by have := h.2.1; omega, add_zero]
    · simp [heq, hp1]
    · simp [hp1, hgt.ne', hgt.le, (by omega : x a + 1 ≤ b.1 a)]
  · rw [ite_eq_right fun h => hp ⟨h.1, h.2.2⟩, ite_eq_right fun h => hp ⟨h.1, h.2.2⟩,
      ite_eq_right fun h => hp ⟨h.1, h.2.2⟩, add_zero]

omit [DecidableEq ι] in
/-- A finite set of sites lies in a cube. -/
private theorem exists_bound (T : Finset (ι → ℤ)) : ∃ R : ℤ, 0 ≤ R ∧ ∀ x ∈ T, ∀ j, |x j| ≤ R :=
  ⟨∑ x ∈ T, ∑ j, |x j|, by positivity, fun x hx j =>
    (single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun x : ι → ℤ => ∑ j, |x j|) (fun _ _ => by positivity) hx)⟩

section Bounded

variable {K : Finset (Bond ι)} {R : ℤ} (hR : ∀ b ∈ K, ∀ j, |b.1 j| ≤ R) {a : ι} {x : ι → ℤ}

include hR

private theorem ind_eq_zero {j : ι} (hx : R < |x j|) (i : ι) : ind K (x, i) = 0 :=
  ite_eq_right fun h => hx.not_ge (hR _ h j)

private theorem ray_eq_zero_of_ne {j : ι} (hj : j ≠ a) (hx : R < |x j|) : ray a K x = 0 := by
  refine sum_eq_zero fun b hb => ite_eq_right ?_
  rintro ⟨-, -, h⟩
  exact hx.not_ge (h j hj ▸ hR b hb j)

private theorem ray_eq_zero_of_gt (hx : R < x a) : ray a K x = 0 :=
  sum_eq_zero fun b hb => ite_eq_right fun h =>
    (hx.trans_le h.2.1).not_ge ((le_abs_self _).trans (hR b hb a))

end Bounded

private theorem eq_of_succ {f : ℕ → ZMod 2} (h : ∀ n, f n = f (n + 1)) (n : ℕ) : f 0 = f n := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans (h n)

/-- **Ray parity.** For an even set `K` the parities of the rays from the two ends of a bond differ
exactly if the bond belongs to `K`. -/
theorem ray_add_ray {K : Finset (Bond ι)} (hK : IsEven K) (a : ι) (x : ι → ℤ) (i : ι) :
    ray a K x + ray a K (shift x i 1) = ind K (x, i) := by
  by_cases hi : i = a
  · subst hi
    rw [ray_step i K x]
    generalize ind K (x, i) = p
    generalize ray i K (shift x i 1) = q
    revert p q; decide
  · obtain ⟨R, -, hR⟩ := exists_bound (K.image Prod.fst)
    replace hR : ∀ b ∈ K, ∀ j, |b.1 j| ≤ R := fun b hb => hR _ (mem_image_of_mem _ hb)
    have key := eq_of_succ (f := fun n : ℕ => ray a K (shift x a n) +
      ray a K (shift (shift x a n) i 1) + ind K (shift x a n, i)) (fun n => by
        have h1 := isEven_iff.1 hK (shift x a n) a i (Ne.symm hi)
        have h2 := ray_step a K (shift x a n)
        have h3 := ray_step a K (shift (shift x a n) i 1)
        rw [shift_comm _ i a] at h3
        rw [shift_shift] at h1 h2 h3
        simp only [Nat.cast_add, Nat.cast_one]
        rw [h2, h3]
        revert h1
        generalize ind K (shift x a n, a) = p
        generalize ind K (shift x a (n + 1), i) = q
        generalize ind K (shift (shift x a n) i 1, a) = r
        generalize ind K (shift x a n, i) = s
        generalize ray a K (shift x a (n + 1)) = t
        generalize ray a K (shift (shift x a (n + 1)) i 1) = u
        revert p q r s t u; decide) (R + |x a| + 1).toNat
    have hx := neg_abs_le (x a)
    have hN : R + |x a| + 1 ≤ ((R + |x a| + 1).toNat : ℤ) := Int.self_le_toNat _
    have hlt : R < shift x a ((R + |x a| + 1).toNat : ℤ) a := by rw [shift_self]; omega
    have h0 : ray a K (shift x a (0 : ℕ)) + ray a K (shift (shift x a (0 : ℕ)) i 1) +
        ind K (shift x a (0 : ℕ), i) = 0 := by
      refine key.trans ?_
      rw [ray_eq_zero_of_gt hR hlt, ray_eq_zero_of_gt hR (by rwa [shift_of_ne _ (Ne.symm hi)]),
        ind_eq_zero hR (hlt.trans_le (le_abs_self _)), add_zero, add_zero]
    rw [Nat.cast_zero, shift_zero] at h0
    revert h0
    generalize ray a K x = p
    generalize ray a K (shift x i 1) = q
    generalize ind K (x, i) = r
    revert p q r; decide

/-- With two directions the ray parity vanishes outside a cube. -/
private theorem ray_bounded {K : Finset (Bond ι)} (hK : IsEven K) {a c : ι} (hc : c ≠ a) :
    ∃ R : ℤ, ∀ x, ray a K x ≠ 0 → ∀ j, |x j| ≤ R := by
  obtain ⟨R, -, hR⟩ := exists_bound (K.image Prod.fst)
  replace hR : ∀ b ∈ K, ∀ j, |b.1 j| ≤ R := fun b hb => hR _ (mem_image_of_mem _ hb)
  refine ⟨R, fun x hx j => ?_⟩
  by_contra hj
  push Not at hj
  by_cases hja : j = a
  · subst hja
    refine hx ?_
    have key := eq_of_succ (f := fun n : ℕ => ray j K (shift x c n)) (fun n => by
      have h := ray_add_ray hK j (shift x c n) c
      rw [ind_eq_zero hR (j := j) (by rwa [shift_of_ne _ hc.symm]), shift_shift] at h
      simp only [Nat.cast_add, Nat.cast_one]
      revert h
      generalize ray j K (shift x c n) = p
      generalize ray j K (shift x c (n + 1)) = q
      revert p q; decide) (R + |x c| + 1).toNat
    simp only [Nat.cast_zero, shift_zero] at key
    rw [key]
    refine ray_eq_zero_of_ne hR hc ?_
    have hx := neg_abs_le (x c)
    have hN : R + |x c| + 1 ≤ ((R + |x c| + 1).toNat : ℤ) := Int.self_le_toNat _
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    rw [shift_self]; omega
  · exact hx (ray_eq_zero_of_ne hR hja hj)

/-! ### The interior -/

section Interior

variable {S : Finset (ι → ℤ)} {K : Finset (Bond ι)}

/-- Going from an interior site in direction `i` one leaves the interior, for the first time
through a bond of `K`. -/
theorem IsInterior.exists_up (h : IsInterior S K) {y : ι → ℤ} (hy : y ∈ S) (i : ι) :
    ∃ n : ℕ, (shift y i n, i) ∈ K ∧ ∀ m : ℕ, m ≤ n → shift y i m ∈ S := by
  classical
  obtain ⟨R, -, hR⟩ := exists_bound S
  have hex : ∃ n : ℕ, shift y i (n + 1) ∉ S := by
    refine ⟨(R + |y i|).toNat, fun hm => ?_⟩
    have h1 := (le_abs_self _).trans (hR _ hm i)
    rw [shift_self] at h1
    have := neg_abs_le (y i)
    have := Int.self_le_toNat (R + |y i|)
    omega
  have hmem : ∀ m : ℕ, m ≤ Nat.find hex → shift y i m ∈ S := by
    rintro (_ | m) hm
    · rwa [Nat.cast_zero, shift_zero]
    · simpa using Nat.find_min hex (Nat.lt_of_succ_le hm)
  refine ⟨Nat.find hex, (h _ _).2 ?_, hmem⟩
  rw [shift_shift]
  have h1 := hmem _ le_rfl
  have h2 := Nat.find_spec hex
  tauto

/-- Going from an interior site against direction `i` one meets a bond of `K`. -/
theorem IsInterior.exists_down (h : IsInterior S K) {y : ι → ℤ} (hy : y ∈ S) (i : ι) :
    ∃ n : ℕ, (shift y i (-(n + 1)), i) ∈ K := by
  classical
  obtain ⟨R, -, hR⟩ := exists_bound S
  have hex : ∃ n : ℕ, shift y i (-(n + 1)) ∉ S := by
    refine ⟨(R + |y i|).toNat, fun hm => ?_⟩
    have h1 := (neg_le_abs _).trans (hR _ hm i)
    rw [shift_self] at h1
    have := le_abs_self (y i)
    have := Int.self_le_toNat (R + |y i|)
    omega
  refine ⟨Nat.find hex, (h _ _).2 ?_⟩
  have h1 : shift y i (-(Nat.find hex : ℤ)) ∈ S := by
    rcases hn : Nat.find hex with _ | m
    · rwa [Nat.cast_zero, neg_zero, shift_zero]
    · simpa using Nat.find_min hex (hn ▸ Nat.lt_succ_self m)
  have h2 := Nat.find_spec hex
  rw [shift_shift, show -((Nat.find hex : ℤ) + 1) + 1 = -(Nat.find hex : ℤ) by ring]
  tauto

/-- A set of bonds has at most one interior. -/
theorem IsInterior.unique [Nonempty ι] {S' : Finset (ι → ℤ)} (h : IsInterior S K)
    (h' : IsInterior S' K) : S = S' := by
  have h0 := h.symmDiff h'
  rw [symmDiff_self] at h0
  rw [← symmDiff_eq_bot, bot_eq_empty, eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨n, hn, -⟩ := h0.exists_up hx (Classical.arbitrary ι)
  exact notMem_empty _ hn

/-- **Every even set is a boundary.** With at least two directions, a finite even set of bonds is
the boundary of exactly one finite set of sites. With one direction this fails: every set of bonds
is then even, and a single bond is not a boundary. -/
theorem IsEven.existsUnique_interior [Nontrivial ι] (hK : IsEven K) : ∃! S, IsInterior S K := by
  obtain ⟨a, c, hc⟩ := exists_pair_ne ι
  obtain ⟨R, hR⟩ := ray_bounded hK hc.symm
  have hS (x : ι → ℤ) : x ∈ (Icc (fun _ => -R) fun _ => R).filter (fun x => ray a K x ≠ 0) ↔
      ray a K x ≠ 0 := by
    rw [mem_filter, and_iff_right_iff_imp, mem_Icc]
    exact fun h => ⟨fun j => (abs_le.1 (hR x h j)).1, fun j => (abs_le.1 (hR x h j)).2⟩
  have hI : IsInterior ((Icc (fun _ => -R) fun _ => R).filter fun x => ray a K x ≠ 0) K := by
    intro x i
    rw [hS, hS]
    have h1 : (x, i) ∈ K ↔ ind K (x, i) ≠ 0 := by simp [ind]
    rw [h1, ← ray_add_ray hK a x i]
    generalize ray a K x = p
    generalize ray a K (shift x i 1) = q
    revert p q; decide
  exact ⟨_, hI, fun S' h' => h'.unique hI⟩

/-- A family of interior sites on different lines in direction `i` gives two bonds of `K` in
direction `i` for each of them. -/
private theorem IsInterior.two_mul_card_le_dir (h : IsInterior S K) (i : ι) {T : Finset (ι → ℤ)}
    (hT : T ⊆ S) (hinj : ∀ y ∈ T, ∀ z ∈ T, (∀ j, j ≠ i → y j = z j) → y = z) :
    2 * T.card ≤ (K.filter fun b => b.2 = i).card := by
  have hex : ∀ p : (ι → ℤ) × Bool, ∃ t : ℤ, p.1 ∈ T →
      (shift p.1 i t, i) ∈ K ∧ (p.2 = true ↔ 0 ≤ t) := by
    rintro ⟨y, c⟩
    by_cases hy : y ∈ T
    · cases c
      · obtain ⟨n, hn⟩ := h.exists_down (hT hy) i
        exact ⟨_, fun _ => ⟨hn, by simp; omega⟩⟩
      · obtain ⟨n, hn, -⟩ := h.exists_up (hT hy) i
        exact ⟨_, fun _ => ⟨hn, by simp⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose t ht using hex
  have hcard : (T ×ˢ (univ : Finset Bool)).card = 2 * T.card := by
    rw [card_product, card_univ, Fintype.card_bool, mul_comm]
  rw [← hcard]
  refine card_le_card_of_injOn (fun p => (shift p.1 i (t p), i)) (fun p hp => ?_) ?_
  · have := (ht p (mem_product.1 hp).1).1
    simpa using this
  · rintro ⟨y, c⟩ hp ⟨z, c'⟩ hq heq
    have hy := (mem_product.1 hp).1
    have hz := (mem_product.1 hq).1
    have heq' : shift y i (t (y, c)) = shift z i (t (z, c')) := congrArg Prod.fst heq
    obtain rfl : y = z := hinj y hy z hz fun j hj => by
      have := congrFun heq' j
      rwa [shift_of_ne _ hj, shift_of_ne _ hj] at this
    have htt := congrFun heq' i
    rw [shift_self, shift_self, add_right_inj] at htt
    have h1 := (ht (y, c) hy).2
    have h2 := (ht (y, c') hz).2
    rw [htt] at h1
    exact Prod.ext rfl (Bool.eq_iff_iff.2 (h1.trans h2.symm))

/-- **Crossing.** If `x` lies in the interior of `K`, the ray from `x` in direction `a` contains a
bond of `K` at distance `r` with `r + 1 ≤ |K| / 2 - 1`. -/
theorem IsInterior.exists_crossing [Nontrivial ι] (h : IsInterior S K) {x : ι → ℤ} (hx : x ∈ S)
    (a : ι) : ∃ r : ℕ, (shift x a r, a) ∈ K ∧ 2 * (r + 1) + 2 ≤ K.card := by
  obtain ⟨c, hc⟩ := exists_ne a
  obtain ⟨r, hr, hS⟩ := h.exists_up hx a
  refine ⟨r, hr, ?_⟩
  have h1 := h.two_mul_card_le_dir a (T := {x}) (singleton_subset_iff.2 hx) (by simp)
  have h2 := h.two_mul_card_le_dir c (T := (range (r + 1)).image fun m : ℕ => shift x a m)
    (fun y hy => by
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hy
      exact hS m (Nat.lt_succ_iff.1 (mem_range.1 hm)))
    (fun y hy z hz hyz => by
      obtain ⟨m, -, rfl⟩ := mem_image.1 hy
      obtain ⟨n, -, rfl⟩ := mem_image.1 hz
      have := hyz a hc.symm
      rw [shift_self, shift_self, add_right_inj] at this
      rw [this])
  rw [card_image_of_injective _ fun m n hmn => by
    have := congrFun hmn a
    simpa [shift_self] using this, card_range] at h2
  rw [card_singleton] at h1
  have h3 : Disjoint (K.filter fun b => b.2 = a) (K.filter fun b => b.2 = c) :=
    disjoint_filter.2 fun b _ hb hb' => hc (hb'.symm.trans hb)
  have h4 := card_le_card (union_subset (filter_subset (fun b : Bond ι => b.2 = a) K)
    (filter_subset (fun b : Bond ι => b.2 = c) K))
  rw [card_union_of_disjoint h3] at h4
  omega

/-- The boundary of a nonempty finite set in `ℤᵈ` has at least `2 d` bonds. -/
theorem IsInterior.two_mul_card_le (h : IsInterior S K) (hS : S.Nonempty) :
    2 * Fintype.card ι ≤ K.card := by
  obtain ⟨x, hx⟩ := hS
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) fun _ _ => mem_univ _]
  calc 2 * Fintype.card ι = ∑ _i : ι, 2 := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun i _ => by
      simpa using h.two_mul_card_le_dir i (T := {x}) (singleton_subset_iff.2 hx) (by simp)

/-- The boundary of a finite set has an even number of bonds. -/
theorem IsInterior.even_card (h : IsInterior S K) : Even K.card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) fun _ _ => mem_univ _]
  refine even_sum _ fun i _ => ?_
  let S' := S.image fun x => shift x i (-1)
  have hS' (x : ι → ℤ) : x ∈ S' ↔ shift x i 1 ∈ S := by
    refine mem_image.trans ⟨?_, fun hx => ⟨_, hx, ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [shift_shift, neg_add_cancel, shift_zero]
    · rw [shift_shift, add_neg_cancel, shift_zero]
  have hcard : S.card = S'.card := (card_image_of_injective _ fun x y hxy => by
    have := congrArg (fun z => shift z i 1) hxy
    simpa only [shift_shift, neg_add_cancel, shift_zero] using this).symm
  have hK : (K.filter fun b => b.2 = i) = (S \ S' ∪ S' \ S).image fun x => (x, i) := by
    ext ⟨x, j⟩
    simp only [mem_filter, mem_image, mem_union, mem_sdiff, hS', Prod.mk.injEq]
    constructor
    · rintro ⟨hx, rfl⟩
      have := (h x j).1 hx
      exact ⟨x, by tauto, rfl, rfl⟩
    · rintro ⟨y, hy, rfl, rfl⟩
      exact ⟨(h y i).2 (by tauto), rfl⟩
  rw [hK, card_image_of_injective _ fun x y hxy => congrArg Prod.fst hxy,
    card_union_of_disjoint (disjoint_sdiff_sdiff), card_sdiff_comm hcard]
  exact ⟨_, rfl⟩

end Interior

/-! ### Bonds at a finite region -/

/-- The bonds with at least one end in `Λ`. -/
def touching (Λ : Finset (ι → ℤ)) : Finset (Bond ι) :=
  Λ ×ˢ univ ∪ (Λ ×ˢ univ).image fun b => (shift b.1 b.2 (-1), b.2)

/-- Membership in `touching`. -/
theorem mem_touching {Λ : Finset (ι → ℤ)} {b : Bond ι} :
    b ∈ touching Λ ↔ b.1 ∈ Λ ∨ shift b.1 b.2 1 ∈ Λ := by
  obtain ⟨x, i⟩ := b
  simp only [touching, mem_union, mem_product, mem_univ, and_true, mem_image, Prod.mk.injEq]
  refine or_congr Iff.rfl ⟨?_, fun h => ⟨(shift x i 1, i), h, ?_, rfl⟩⟩
  · rintro ⟨⟨y, j⟩, hy, rfl, rfl⟩
    rwa [shift_shift, neg_add_cancel, shift_zero]
  · rw [shift_shift, add_neg_cancel, shift_zero]

/-- If the interior of `K` lies in `Λ`, every bond of `K` has an end in `Λ`. -/
theorem IsInterior.subset_touching {S Λ : Finset (ι → ℤ)} {K : Finset (Bond ι)}
    (h : IsInterior S K) (hS : S ⊆ Λ) : K ⊆ touching Λ := fun b hb => by
  have h1 := (h b.1 b.2).1 hb
  rw [mem_touching]
  by_cases hx : b.1 ∈ S
  · exact Or.inl (hS hx)
  · exact Or.inr (hS (by tauto))

/-- If all bonds of `K` have an end in a box, the interior of `K` lies in the box. -/
theorem IsInterior.subset_box {S : Finset (ι → ℤ)} {K : Finset (Bond ι)} (h : IsInterior S K)
    {lo hi : ι → ℤ} (hK : K ⊆ touching (Icc lo hi)) : S ⊆ Icc lo hi := by
  intro x hx
  rw [mem_Icc]
  refine ⟨fun j => not_lt.1 fun (hj : x j < lo j) => ?_,
    fun j => not_lt.1 fun (hj : hi j < x j) => ?_⟩
  · obtain ⟨n, hn⟩ := h.exists_down hx j
    rcases mem_touching.1 (hK hn) with h1 | h1 <;>
    · have := (mem_Icc.1 h1).1 j
      simp only [shift_self] at this
      omega
  · obtain ⟨n, hn, -⟩ := h.exists_up hx j
    rcases mem_touching.1 (hK hn) with h1 | h1 <;>
    · have := (mem_Icc.1 h1).2 j
      simp only [shift_self] at this
      omega

/-! ### Minimal even sets -/

/-- A nonempty even set of bonds without a smaller nonempty even subset. -/
def MinEven (K : Finset (Bond ι)) : Prop :=
  K.Nonempty ∧ IsEven K ∧ ∀ T ⊆ K, T.Nonempty → IsEven T → T = K

/-- If `x` lies in the interior of `E`, then `E` contains a minimal even set with `x` in its
interior. -/
theorem IsInterior.exists_minEven [Nontrivial ι] {S : Finset (ι → ℤ)} {E : Finset (Bond ι)}
    (h : IsInterior S E) {x : ι → ℤ} (hx : x ∈ S) :
    ∃ K ⊆ E, MinEven K ∧ ∃ S', IsInterior S' K ∧ x ∈ S' := by
  classical
  obtain ⟨K, hK, hmin⟩ := exists_min_image
    (E.powerset.filter fun K => ∃ S', IsInterior S' K ∧ x ∈ S') card
    ⟨E, mem_filter.2 ⟨mem_powerset_self E, S, h, hx⟩⟩
  simp only [mem_filter, mem_powerset] at hK hmin
  obtain ⟨hKE, S', hS', hxS'⟩ := hK
  refine ⟨K, hKE, ⟨?_, hS'.isEven, fun T hT hTne hTe => ?_⟩, S', hS', hxS'⟩
  · obtain ⟨n, hn, -⟩ := hS'.exists_up hxS' (Classical.arbitrary ι)
    exact ⟨_, hn⟩
  · obtain ⟨U, hU, -⟩ := hTe.existsUnique_interior
    by_cases hxU : x ∈ U
    · exact eq_of_subset_of_card_le hT (hmin T ⟨hT.trans hKE, U, hU, hxU⟩)
    · have h1 := hS'.symmDiff hU
      rw [symmDiff_of_ge (a := K) hT] at h1
      have h2 := hmin (K \ T) ⟨sdiff_subset.trans hKE, _, h1,
        mem_symmDiff.2 (Or.inl ⟨hxS', hxU⟩)⟩
      exact absurd h2 (card_lt_card (sdiff_ssubset hT hTne)).not_ge

/-- **The smallest contours.** The `2 d` bonds at one site form a minimal even set. So the bound
`IsInterior.two_mul_card_le` is attained. -/
theorem minEven_touching_singleton [Nontrivial ι] (x : ι → ℤ) :
    MinEven (touching {x}) ∧ IsInterior {x} (touching {x}) ∧
      (touching {x}).card = 2 * Fintype.card ι := by
  have hI : IsInterior {x} (touching {x}) := fun y i => by
    have hne : ¬(y = x ∧ shift y i 1 = x) := by
      rintro ⟨rfl, h⟩
      have := congrFun h i
      rw [shift_self] at this
      omega
    rw [mem_touching, mem_singleton, mem_singleton]
    tauto
  have hle : (touching {x}).card ≤ 2 * Fintype.card ι := by
    refine (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans_eq ?_)
    rw [card_product, card_singleton, one_mul, card_univ, two_mul]
  have hcard := le_antisymm hle (hI.two_mul_card_le (singleton_nonempty x))
  refine ⟨⟨?_, hI.isEven, fun T hT hTne hTe => ?_⟩, hI, hcard⟩
  · exact card_pos.1 (by rw [hcard]; exact Nat.mul_pos two_pos Fintype.card_pos)
  · obtain ⟨U, hU, -⟩ := hTe.existsUnique_interior
    refine eq_of_subset_of_card_le hT (hcard.trans_le (hU.two_mul_card_le ?_))
    obtain ⟨⟨y, i⟩, hy⟩ := hTne
    by_contra hU0
    rw [not_nonempty_iff_eq_empty] at hU0
    exact (hU y i).1 hy (by simp [hU0])

/-- **Number of minimal even sets through a bond.** At most `3 ^ (m - 1)` minimal even sets of `m`
bonds contain a given bond, in every dimension. This is `card_minUndetected_le` for the matrix whose
rows are the elementary squares. -/
theorem card_minEven_le (b : Bond ι) {m : ℕ} (𝒮 : Finset (Finset (Bond ι)))
    (h𝒮 : ∀ K ∈ 𝒮, b ∈ K ∧ K.card = m ∧ MinEven K) : 𝒮.card ≤ 3 ^ (m - 1) := by
  classical
  let F : Finset (Bond ι) := insert b (𝒮.biUnion id)
  have hF : ∀ K ∈ 𝒮, K ⊆ F := fun K hK =>
    (subset_biUnion_of_mem id hK).trans (subset_insert _ _)
  let H : Matrix {r : (ι → ℤ) × ι × ι // r.2.1 ≠ r.2.2} F (ZMod 2) := fun r c =>
    if c.1 ∈ plaq r.1.1 r.1.2.1 r.1.2.2 then 1 else 0
  let emb : F ↪ Bond ι := Function.Embedding.subtype _
  have hH (T : Finset F) : Undetected H T ↔ IsEven (T.map emb) := by
    rw [undetected_iff_even]
    have hc (r : {r : (ι → ℤ) × ι × ι // r.2.1 ≠ r.2.2}) :
        (T.filter fun c => H r c ≠ 0).card =
          (T.map emb ∩ plaq r.1.1 r.1.2.1 r.1.2.2).card := by
      rw [← filter_mem_eq_inter, filter_map, card_map]
      congr 1
      ext c
      rw [mem_filter, mem_filter]
      simp [H, emb]
    simp only [hc]
    exact ⟨fun h x i j hij => h ⟨(x, i, j), hij⟩, fun h r => h _ _ _ r.2⟩
  let pull : Finset (Bond ι) → Finset F := fun K => K.subtype (· ∈ F)
  have hpull : ∀ K ∈ 𝒮, (pull K).map emb = K := fun K hK =>
    subtype_map_of_mem fun x hx => hF K hK hx
  have hrow (r) : (univ.filter fun c => H r c ≠ 0).card ≤ 4 := by
    rw [← card_map emb]
    refine (card_le_card (t := plaq r.1.1 r.1.2.1 r.1.2.2) fun c hc => ?_).trans card_le_four
    obtain ⟨c, hc, rfl⟩ := mem_map.1 hc
    simpa [H, emb] using hc
  have hcard := card_minUndetected_le (m := m) hrow ⟨b, mem_insert_self _ _⟩ (𝒮.image pull) (by
    intro L hL
    obtain ⟨K, hK, rfl⟩ := mem_image.1 hL
    obtain ⟨hbK, hm, hne, he, hmin⟩ := h𝒮 K hK
    refine ⟨mem_subtype.2 hbK, ?_, ?_, ?_, fun T hT hTne hT0 => ?_⟩
    · rw [← card_map emb, hpull K hK, hm]
    · rw [← map_nonempty (f := emb), hpull K hK]; exact hne
    · rw [hH, hpull K hK]; exact he
    · refine map_injective emb ?_
      rw [hpull K hK]
      exact hmin _ (hpull K hK ▸ map_subset_map.2 hT) (hTne.map) ((hH T).1 hT0))
  rwa [card_image_of_injOn fun K hK L hL hKL => by
    rw [← hpull K hK, ← hpull L hL, hKL]] at hcard

/-- **Number of contours around a site.** In dimension at least two, at most
`(m / 2 - 1) 3 ^ (m - 1)` minimal even sets of `m` bonds have the site `x` in their interior. -/
theorem card_minEven_interior_le [Nontrivial ι] (x : ι → ℤ) {m : ℕ}
    (𝒮 : Finset (Finset (Bond ι)))
    (h𝒮 : ∀ K ∈ 𝒮, K.card = m ∧ MinEven K ∧ ∃ S, IsInterior S K ∧ x ∈ S) :
    𝒮.card ≤ (m / 2 - 1) * 3 ^ (m - 1) := by
  classical
  obtain ⟨a⟩ : Nonempty ι := inferInstance
  have hcover : 𝒮 ⊆ (range (m / 2 - 1)).biUnion fun r =>
      𝒮.filter fun K => (shift x a r, a) ∈ K := fun K hK => by
    obtain ⟨hm, -, S, hS, hx⟩ := h𝒮 K hK
    obtain ⟨r, hr, hle⟩ := hS.exists_crossing hx a
    exact mem_biUnion.2 ⟨r, mem_range.2 (by omega), mem_filter.2 ⟨hK, hr⟩⟩
  refine (card_le_card hcover).trans ?_
  have := card_biUnion_le_card_mul (range (m / 2 - 1))
    (fun r => 𝒮.filter fun K => (shift x a r, a) ∈ K) (3 ^ (m - 1)) fun r _ =>
      card_minEven_le (shift x a r, a) _ fun K hK =>
        ⟨(mem_filter.1 hK).2, (h𝒮 K (mem_filter.1 hK).1).1, (h𝒮 K (mem_filter.1 hK).1).2.1⟩
  rwa [card_range] at this

end SKEFTHawking.IsingContour
