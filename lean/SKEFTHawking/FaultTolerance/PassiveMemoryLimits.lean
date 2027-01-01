/-
Energy barriers of toric codes: point-like and loop-like violated checks.

Setting. The energy is `-J` per satisfied and `J` per violated check (`ThermalChecks.energy`),
and the errors change by single flips (`IsFlipPath`). Two check matrices of the torus
`(ZMod L) ^ n` are compared.

* Errors on bonds, checks on vertices (`bdMatrix n L 0`). This is one of the two error types of
  the toric code with qubits on bonds, for `n = 2` and for `n = 3`. A string of `m` bonds has
  exactly two violated checks for every `0 < m < L` (`card_violated_bondString`), and closed
  around the torus it is a nontrivial logical operator. So a path of single flips leads from the
  trivial to a nontrivial class with energy at most `4J` above the start
  (`exists_path_energy_le`), for every `L ≥ 2`.
* Errors on faces, checks on edges (`bdMatrix n L 1`). Every path of single flips between two
  errors without violated checks that lie in different classes passes a connected closed set of
  at least `L - 1` violated checks (`exists_large_cluster_of_path`). For both error
  types of the four-dimensional code the energy on the way is at least `2J(L - 1)` above the
  start (`FourDToric.exists_energy_ge_X`, `FourDToric.exists_energy_ge_Z`).
* `le_flux_heatBath`, `hasDerivAt_survival_points`: for vertex checks, every decoder and the
  heat bath started thermally in a sector of the decoder, the survival probability in the sector
  falls at time zero with a slope of at least `r x^4 / (1 + x^2)`, `x = exp (-2βJ)`. This does
  not depend on `L`.

Limits. These are statements about the energy landscape and about the slope at time zero of one
dynamics. A barrier is not by itself a lifetime: entropy and returns to the sector are not
treated, and no upper bound on the memory time of the codes with point-like checks is claimed.
What fails for them is the argument of `FourDToricMemory`, which needs large clusters of
violated checks between two classes.

Prior work: Dennis, Kitaev, Landahl and Preskill, J. Math. Phys. 43, 4452 (2002); Bravyi and
Terhal, New J. Phys. 11, 043029 (2009), for barriers of local stabilizer codes in two
dimensions; Alicki, Horodecki, Horodecki and Horodecki, Open Syst. Inf. Dyn. 17, 1 (2010).
Nothing here is claimed as new.
-/

import SKEFTHawking.FaultTolerance.FourDToricStoredState

noncomputable section

namespace SKEFTHawking.FaultTolerance

open Finset Matrix ReversibleExit

/-! ### Paths of single flips -/

namespace ThermalChecks

variable {ι ρ : Type*} [DecidableEq ι]

/-- The first `M` steps of `e` flip one bit each. -/
def IsFlipPath (M : ℕ) (e : ℕ → ι → ZMod 2) : Prop :=
  ∀ m < M, ∃ i, e (m + 1) = e m + Pi.single i 1

/-- Every bit string is reached from zero by single flips. -/
theorem exists_isFlipPath [Fintype ι] (v : ι → ZMod 2) :
    ∃ M e, IsFlipPath M e ∧ e 0 = 0 ∧ e M = v := by
  have key : ∀ s : Finset ι, ∃ M e, IsFlipPath M e ∧ e 0 = 0 ∧
      e M = ∑ i ∈ s, (Pi.single i 1 : ι → ZMod 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ => 0, fun m hm => absurd hm (Nat.not_lt_zero m), rfl, by simp⟩
    | insert i s hi ih =>
      obtain ⟨M, e, he, h0, hM⟩ := ih
      refine ⟨M + 1, fun m => if m ≤ M then e m else e M + Pi.single i 1, fun m hm => ?_, ?_, ?_⟩
      · obtain h | rfl := Nat.lt_succ_iff_lt_or_eq.1 hm
        · obtain ⟨j, hj⟩ := he m h
          exact ⟨j, by simp only [h.le, Nat.succ_le_of_lt h, ite_true, hj]⟩
        · exact ⟨i, by simp⟩
      · simpa using h0
      · simp [hM, sum_insert hi, add_comm]
  obtain ⟨M, e, he, h0, hM⟩ := key (binSupp v)
  refine ⟨M, e, he, h0, hM.trans (funext fun j => ?_)⟩
  rw [Finset.sum_apply]
  by_cases hj : v j = 0
  · simp [Pi.single_apply, hj]
  · have h1 : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
    simp [Pi.single_apply, h1 _ hj]

variable [Fintype ι] [Fintype ρ] [DecidableEq ρ]

/-- Adding a bit string with at most `k` violated checks lowers the thermal weight at most by
the factor `x ^ k`. -/
private theorem pow_mul_thermal_le (H : Matrix ρ ι (ZMod 2)) {β J : ℝ}
    (hx : Real.exp (-(2 * β * J)) ≤ 1) {s : ι → ZMod 2} {k : ℕ}
    (hs : (binSupp (H *ᵥ s)).card ≤ k) (e : ι → ZMod 2) :
    Real.exp (-(2 * β * J)) ^ k * thermal H β J e ≤ thermal H β J (e + s) := by
  have hsub : binSupp (H *ᵥ (e + s)) ⊆ binSupp (H *ᵥ e) ∪ binSupp (H *ᵥ s) := fun c hc => by
    rw [mem_union, mem_binSupp, mem_binSupp]
    rw [mem_binSupp, mulVec_add, Pi.add_apply] at hc
    by_contra h
    push Not at h
    rw [h.1, h.2, add_zero] at hc
    exact hc rfl
  have hcard : (binSupp (H *ᵥ (e + s))).card ≤ k + (binSupp (H *ᵥ e)).card := by
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega
  rw [thermal_eq, thermal_eq, ← mul_div_assoc, ← pow_add]
  exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one (Real.exp_pos _).le hx hcard)
    (sum_nonneg fun _ _ => (pow_pos (Real.exp_pos _) _).le)

open Classical in
/-- The errors that the decoder `D` completes to an element of `W`. -/
def decodedSector (H : Matrix ρ ι (ZMod 2)) (W : Submodule (ZMod 2) (ι → ZMod 2))
    (D : (ρ → ZMod 2) → ι → ZMod 2) : Finset (ι → ZMod 2) :=
  univ.filter fun e => e + D (H *ᵥ e) ∈ W

omit [Fintype ρ] [DecidableEq ρ] in
/-- Membership in the sector of a decoder. -/
theorem mem_decodedSector {H : Matrix ρ ι (ZMod 2)} {W : Submodule (ZMod 2) (ι → ZMod 2)}
    {D : (ρ → ZMod 2) → ι → ZMod 2} {e : ι → ZMod 2} :
    e ∈ decodedSector H W D ↔ e + D (H *ᵥ e) ∈ W := by simp [decodedSector]

/-- **A cheap path gives a flux.** Flip the distinct bits `f 0, ..., f (N-1)` one after the
other. Let at most `a` checks be violated on the way and none at the end, let the sum of the
flips lie outside `W`, and let every bit be in at most `b` checks. Then for every decoder `D` the
heat-bath flux out of the sector `decodedSector H W D` is at least `r x^(a+b) / (1 + x^b)` times
the thermal weight of the sector, `x = exp (-2βJ) ≤ 1`. The number `N` of flips does not enter.

Proof: shifted by the partial sums of the path, every error of the sector leaves the sector at
some step. A shift costs at most the factor `x^a`, and a flip has at least the rate
`r x^b / (1 + x^b)`. -/
theorem le_flux_heatBath (H : Matrix ρ ι (ZMod 2)) (W : Submodule (ZMod 2) (ι → ZMod 2))
    (D : (ρ → ZMod 2) → ι → ZMod 2) {β J r : ℝ} (hx : Real.exp (-(2 * β * J)) ≤ 1) (hr : 0 ≤ r)
    {N a b : ℕ} {f : ℕ → ι} (hf : Set.InjOn f (range N))
    (hclosed : H *ᵥ ∑ j ∈ range N, Pi.single (f j) 1 = 0)
    (hN : ∑ j ∈ range N, Pi.single (f j) 1 ∉ W)
    (ha : ∀ m ≤ N, (binSupp (H *ᵥ ∑ j ∈ range m, Pi.single (f j) 1)).card ≤ a)
    (hb : ∀ i, (univ.filter fun c => H c i ≠ 0).card ≤ b) :
    r * Real.exp (-(2 * β * J)) ^ (a + b) / (1 + Real.exp (-(2 * β * J)) ^ b) *
      ∑ e ∈ decodedSector H W D, thermal H β J e ≤
        flux (heatBath H β J r) (thermal H β J) (decodedSector H W D) := by
  classical
  set x := Real.exp (-(2 * β * J)) with hxdef
  have hx0 : 0 < x := Real.exp_pos _
  set G := decodedSector H W D with hG
  set π := thermal H β J with hπ
  have hπ0 : ∀ e, 0 < π e := thermal_pos H β J
  obtain ⟨hQ, -, -⟩ := heatBath_spec H β J hr
  let s : ℕ → ι → ZMod 2 := fun m => ∑ j ∈ range m, Pi.single (f j) 1
  have hs : ∀ m, s (m + 1) = s m + Pi.single (f m) 1 := fun m => sum_range_succ _ m
  set q := r * x ^ b / (1 + x ^ b) with hq
  have hq0 : 0 ≤ q := by positivity
  -- every flip has at least the rate `q`
  have hrate : ∀ e i, q ≤ heatBath H β J r e (e + Pi.single i 1) := fun e i => by
    have h1 : x ^ b * π e ≤ π (e + Pi.single i 1) :=
      pow_mul_thermal_le H hx (by rw [mulVec_single_one]; exact hb i) e
    rw [heatBath_flip, hq, div_le_div_iff₀ (by positivity) (add_pos (hπ0 _) (hπ0 _))]
    nlinarith [mul_le_mul_of_nonneg_left h1 hr]
  -- the flips of the path that leave `G`
  have hstep : ∀ e ∈ G, ∑ m ∈ range N, (if e + Pi.single (f m) 1 ∉ G then π e * q else 0) ≤
      ∑ y ∈ Gᶜ, π e * heatBath H β J r e y := fun e he => by
    rw [← sum_filter]
    have hinj : Set.InjOn (fun m => e + Pi.single (f m) (1 : ZMod 2))
        ((range N).filter fun m => e + Pi.single (f m) 1 ∉ G) := fun m hm m' hm' h => by
      refine hf (mem_filter.1 (mem_coe.1 hm)).1 (mem_filter.1 (mem_coe.1 hm')).1 ?_
      have h1 := congrFun (add_left_cancel h) (f m)
      rw [Pi.single_eq_same, Pi.single_apply] at h1
      by_contra hne
      rw [ite_eq_right hne] at h1
      exact one_ne_zero h1
    refine (sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hrate e (f m)) (hπ0 e).le).trans ?_
    rw [← sum_image (f := fun y => π e * heatBath H β J r e y) hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y hy _ =>
      mul_nonneg (hπ0 e).le (hQ.rate_nonneg _ _ fun h => mem_compl.1 hy (h ▸ he))
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hy
    exact mem_compl.2 (mem_filter.1 hm).2
  -- every state of `G` leaves `G` somewhere along its path
  have hexit : ∀ e ∈ G, ∃ m ∈ range N, e + s m ∈ G ∧ e + s (m + 1) ∉ G := fun e he => by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ m ≤ N, e + s m ∈ G := by
      intro m
      induction m with
      | zero => intro _; simpa [s] using he
      | succ m ih => exact fun hm => hcon m (mem_range.2 hm) (ih (by omega))
    have h2 := mem_decodedSector.1 (h1 N le_rfl)
    have h3 := mem_decodedSector.1 he
    rw [mulVec_add, hclosed, add_zero, add_right_comm] at h2
    exact hN ((W.add_mem_iff_right h3).1 h2)
  have hcount : ∀ e ∈ G, x ^ a * π e ≤
      ∑ m ∈ range N, if e + s m ∈ G ∧ e + s (m + 1) ∉ G then π (e + s m) else 0 := fun e he => by
    obtain ⟨m, hm, hmG⟩ := hexit e he
    refine le_trans ?_ (single_le_sum (fun m _ => ?_) hm)
    · rw [ite_eq_left hmG]
      exact pow_mul_thermal_le H hx (ha m (mem_range.1 hm).le) e
    · split_ifs; exacts [(hπ0 _).le, le_rfl]
  have hmain : x ^ a * ∑ e ∈ G, π e ≤
      ∑ e ∈ G, ∑ m ∈ range N, if e + Pi.single (f m) 1 ∉ G then π e else 0 := by
    calc x ^ a * ∑ e ∈ G, π e
        ≤ ∑ e ∈ G, ∑ m ∈ range N,
            if e + s m ∈ G ∧ e + s (m + 1) ∉ G then π (e + s m) else 0 := by
          rw [mul_sum]; exact sum_le_sum hcount
      _ ≤ ∑ e, ∑ m ∈ range N,
            if e + s m ∈ G ∧ e + s (m + 1) ∉ G then π (e + s m) else 0 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ G) fun e _ _ => sum_nonneg fun m _ => by
            split_ifs; exacts [(hπ0 _).le, le_rfl]
      _ = ∑ m ∈ range N, ∑ e, if e ∈ G ∧ e + Pi.single (f m) 1 ∉ G then π e else 0 := by
          rw [sum_comm]
          refine sum_congr rfl fun m _ => ?_
          simp only [hs, ← add_assoc]
          exact Equiv.sum_comp (Equiv.addRight (s m))
            fun e => if e ∈ G ∧ e + Pi.single (f m) 1 ∉ G then π e else 0
      _ = _ := by
          rw [sum_comm, ← sum_filter_add_sum_filter_not univ (· ∈ G), add_eq_left.2, sum_filter]
          · rw [← sum_filter, filter_mem_eq_inter, univ_inter]
            exact sum_congr rfl fun e he => sum_congr rfl fun m _ => by simp [he]
          · exact sum_eq_zero fun e he => sum_eq_zero fun m _ =>
              ite_eq_right fun h => (mem_filter.1 he).2 h.1
  calc r * x ^ (a + b) / (1 + x ^ b) * ∑ e ∈ G, π e = q * (x ^ a * ∑ e ∈ G, π e) := by
        rw [hq, pow_add]; ring
    _ ≤ q * ∑ e ∈ G, ∑ m ∈ range N, if e + Pi.single (f m) 1 ∉ G then π e else 0 :=
        mul_le_mul_of_nonneg_left hmain hq0
    _ = ∑ e ∈ G, ∑ m ∈ range N, if e + Pi.single (f m) 1 ∉ G then π e * q else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun e _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun m _ => by split_ifs <;> ring
    _ ≤ _ := sum_le_sum hstep

end ThermalChecks

/-! ### Point-like violated checks: a string of bonds -/

namespace TorusCells

open ThermalChecks

variable {n L : ℕ}

/-- The string of `m` bonds from the origin in the direction `i`. -/
def bondString (L : ℕ) (i : Fin n) (m : ℕ) : Cell n L 1 → ZMod 2 :=
  ∑ j ∈ range m, Pi.single (edgeAt (Pi.single i (j : ZMod L)) i) 1

/-- The vertex at distance `m` from the origin in the direction `i`. -/
def stringEnd (L : ℕ) (i : Fin n) (m : ℕ) : Cell n L 0 := (Pi.single i (m : ZMod L), ⟨∅, rfl⟩)

variable [NeZero L]

/-- **A string of bonds violates checks at its two ends only.** -/
theorem bdMatrix_mulVec_bondString (hL : 2 ≤ L) (i : Fin n) (m : ℕ) :
    bdMatrix n L 0 *ᵥ bondString L i m =
      Pi.single (stringEnd L i 0) 1 + Pi.single (stringEnd L i m) 1 := by
  induction m with
  | zero =>
    rw [bondString, range_zero, sum_empty, mulVec_zero]
    exact (bits_add_self _).symm
  | succ m ih =>
    have h1 : bdMatrix n L 0 *ᵥ Pi.single (edgeAt (Pi.single i (m : ZMod L)) i) 1 =
        Pi.single (stringEnd L i m) 1 + Pi.single (stringEnd L i (m + 1)) 1 := by
      have hhead : head (edgeAt (Pi.single i (m : ZMod L)) i) = stringEnd L i (m + 1) := by
        refine Prod.ext (funext fun j => ?_) rfl
        by_cases hj : j = i
        · subst hj; simp [head, edgeAt, stringEnd]
        · simp [head, edgeAt, stringEnd, hj]
      funext r
      rw [mulVec_single_one, Pi.add_apply, Pi.single_apply, Pi.single_apply, ← hhead]
      exact (hasEnds_bdMatrix hL).apply_eq r _
    rw [bondString, sum_range_succ, mulVec_add, h1]
    change bdMatrix n L 0 *ᵥ bondString L i m + _ = _
    rw [ih, add_assoc, ← add_assoc (Pi.single (stringEnd L i m) 1), bits_add_self, zero_add]

private theorem binSupp_pair (u v : Cell n L 0) :
    binSupp (Pi.single u 1 + Pi.single v 1 : Cell n L 0 → ZMod 2) ⊆ {u, v} := fun c hc => by
  rw [mem_binSupp, Pi.add_apply, Pi.single_apply, Pi.single_apply] at hc
  rw [mem_insert, mem_singleton]
  by_contra h
  push Not at h
  simp [h.1, h.2] at hc

/-- **Two violated checks at every length.** A straight string of `m` bond errors, `0 < m < L`,
violates exactly two vertex checks. -/
theorem card_violated_bondString (i : Fin n) {m : ℕ} (h0 : 0 < m) (hm : m < L) :
    (binSupp (bdMatrix n L 0 *ᵥ bondString L i m)).card = 2 := by
  have hne : stringEnd L i 0 ≠ stringEnd L i m := fun h => by
    have h1 := congrFun (congrArg Prod.fst h) i
    simp only [stringEnd, Pi.single_eq_same] at h1
    have h2 := (ZMod.natCast_eq_natCast_iff' 0 m L).1 h1
    rw [Nat.zero_mod, Nat.mod_eq_of_lt hm] at h2
    omega
  rw [bdMatrix_mulVec_bondString (by omega)]
  refine (congrArg card ?_).trans (card_pair hne)
  refine (binSupp_pair _ _).antisymm fun c hc => ?_
  rw [mem_insert, mem_singleton] at hc
  rw [mem_binSupp]
  obtain rfl | rfl := hc <;> simp [hne, hne.symm]

private theorem card_violated_le (hL : 2 ≤ L) (i : Fin n) (m : ℕ) :
    (binSupp (bdMatrix n L 0 *ᵥ bondString L i m)).card ≤ 2 := by
  rw [bdMatrix_mulVec_bondString hL]
  exact (card_le_card (binSupp_pair _ _)).trans card_le_two

/-- The closed string violates no check. -/
theorem bdMatrix_mulVec_bondString_self (hL : 2 ≤ L) (i : Fin n) :
    bdMatrix n L 0 *ᵥ bondString L i L = 0 := by
  have h : stringEnd L i L = stringEnd L i 0 := by simp [stringEnd]
  rw [bdMatrix_mulVec_bondString hL, h]
  exact bits_add_self _

/-- The closed string is not a boundary of faces: it crosses a dual plane once. -/
theorem bondString_self_not_boundary (i : Fin n) :
    ¬∃ b, bdMatrix n L 1 *ᵥ b = bondString L i L := by
  rintro ⟨b, hb⟩
  have h0 : crossings {i} (fun _ => 0) (ext 1 (bondString L i L)) = 0 := by
    rw [← hb, ext_bdMatrix_mulVec, crossings_bd]
  have hone : ∀ j ∈ range L, crossings {i} (fun _ => 0)
      (ext 1 (Pi.single (edgeAt (Pi.single i (j : ZMod L)) i) 1 : Cell n L 1 → ZMod 2)) =
        if j = 0 then 1 else 0 := fun j hj => by
    rw [crossings_apply, sum_eq_single_of_mem (Pi.single i (j : ZMod L)) (mem_univ _)
      fun p _ hp => ?_]
    · have h1 : (∀ k ∈ ({i} : Finset (Fin n)), (Pi.single i (j : ZMod L) : Fin n → ZMod L) k = 0)
          ↔ j = 0 := by
        simp only [mem_singleton, forall_eq, Pi.single_eq_same]
        rw [ZMod.natCast_eq_zero_iff]
        exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h (mem_range.1 hj), fun h => h ▸ dvd_zero _⟩
      rw [if_congr h1 rfl rfl, ext_of_card _ _ (card_singleton i)]
      simp [edgeAt]
    · have h1 : (p, ⟨{i}, card_singleton i⟩) ≠ edgeAt (Pi.single i (j : ZMod L)) i :=
        fun h => hp (congrArg Prod.fst h)
      rw [ext_of_card _ _ (card_singleton i), Pi.single_apply, ite_eq_right h1, ite_self]
  rw [bondString, map_sum, map_sum, sum_congr rfl hone, sum_ite_eq',
    ite_eq_left (mem_range.2 (NeZero.pos L))] at h0
  exact one_ne_zero h0

/-- **A barrier of at most `4J`.** For errors on the bonds of the `n`-dimensional torus and
checks on the vertices, `L` single flips lead from no error to a closed string that is not a
boundary of faces, a nontrivial logical operator. On the way the energy is never more than `4J`
above the start, for every `L ≥ 2`. The case `n = 2` is the two-dimensional toric code, `n = 3`
the error type with point-like violated checks of the three-dimensional one. -/
theorem exists_path_energy_le (hL : 2 ≤ L) (i : Fin n) {J : ℝ} (hJ : 0 ≤ J) :
    ∃ e : ℕ → Cell n L 1 → ZMod 2, IsFlipPath L e ∧ e 0 = 0 ∧ bdMatrix n L 0 *ᵥ e L = 0 ∧
      (¬∃ b, bdMatrix n L 1 *ᵥ b = e L) ∧
      ∀ m, energy (bdMatrix n L 0) J (e m) ≤ energy (bdMatrix n L 0) J 0 + 4 * J := by
  refine ⟨bondString L i, fun m _ => ⟨_, sum_range_succ _ m⟩, sum_range_zero _,
    bdMatrix_mulVec_bondString_self hL i, bondString_self_not_boundary i, fun m => ?_⟩
  have h1 : ((binSupp (bdMatrix n L 0 *ᵥ bondString L i m)).card : ℝ) ≤ 2 := by
    exact_mod_cast card_violated_le hL i m
  have h2 : (0 : ℝ) ≤ (binSupp (bdMatrix n L 0 *ᵥ (0 : Cell n L 1 → ZMod 2))).card :=
    Nat.cast_nonneg _
  rw [energy_eq, energy_eq]
  nlinarith [mul_le_mul_of_nonneg_left h1 hJ, mul_nonneg hJ h2]

/-- **With point-like violated checks a sector is left at a rate that does not depend on `L`.**
Errors are on bonds, checks on vertices, and `D` is any decoder with a nonempty sector; for
`D 0 = 0` the sector contains the error `0`. For the heat bath started from the thermal law
conditioned on the sector, the survival probability in the sector has at time zero the slope `-s`
with `s ≥ r x^4 / (1 + x^2)`, `x = exp (-2βJ)`. In `FourDToricMemory` the bound on the loss per
time is exponentially small in `L` at low temperature. Only the slope at time zero is bounded: an
error that leaves the sector may return, so this is not a bound on the memory time. -/
theorem hasDerivAt_survival_points (hL : 2 ≤ L) (i : Fin n) {β J r : ℝ} (hβJ : 0 ≤ β * J)
    (hr : 0 ≤ r) (D : (Cell n L 0 → ZMod 2) → Cell n L 1 → ZMod 2)
    (hG : (decodedSector (bdMatrix n L 0)
      (LinearMap.range (bdMatrix n L 1).mulVecLin) D).Nonempty) :
    ∃ s, HasDerivAt (survival (heatBath (bdMatrix n L 0) β J r) (thermal (bdMatrix n L 0) β J)
        (decodedSector (bdMatrix n L 0) (LinearMap.range (bdMatrix n L 1).mulVecLin) D)) (-s) 0 ∧
      r * Real.exp (-(2 * β * J)) ^ 4 / (1 + Real.exp (-(2 * β * J)) ^ 2) ≤ s := by
  have hx : Real.exp (-(2 * β * J)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hn : 0 + 1 + (n - 1) = n := by have := i.pos; omega
  refine ⟨_, hasDerivAt_survival_zero (heatBath_spec _ β J hr).1.row_sum _ _, ?_⟩
  rw [le_div_iff₀ (sum_pos (fun e _ => thermal_pos _ β J e) hG)]
  refine le_flux_heatBath (N := L) (a := 2) (b := 2)
    (f := fun j => edgeAt (Pi.single i (j : ZMod L)) i) _ _ D hx hr ?_
    (bdMatrix_mulVec_bondString_self hL i)
    (fun h => bondString_self_not_boundary i (LinearMap.mem_range.1 h))
    (fun m _ => card_violated_le hL i m) fun e => card_col_bdMatrix_le (k := 0) hn e
  intro j hj j' hj' h
  have h1 := congrFun (congrArg Prod.fst h) i
  simp only [edgeAt, Pi.single_eq_same] at h1
  have h2 := (ZMod.natCast_eq_natCast_iff' j j' L).1 h1
  rwa [Nat.mod_eq_of_lt (mem_range.1 (mem_coe.1 hj)),
    Nat.mod_eq_of_lt (mem_range.1 (mem_coe.1 hj'))] at h2

/-! ### Loop-like violated checks: a barrier that grows with `L` -/

/-- **Every path between two classes passes a large cluster.** Errors are on the faces and checks
on the edges of the `n`-dimensional torus. Let `M` single flips lead from `e 0` to `e M`, both
without violated checks, and let `e 0 + e M` not be a boundary of cubes. Then at some step the
violated checks contain a connected closed set of at least `L - 1` edges. -/
theorem exists_large_cluster_of_path {M : ℕ} {e : ℕ → Cell n L 2 → ZMod 2} (he : IsFlipPath M e)
    (h0 : bdMatrix n L 1 *ᵥ e 0 = 0) (hM : bdMatrix n L 1 *ᵥ e M = 0)
    (hne : ¬∃ b, bdMatrix n L 2 *ᵥ b = e 0 + e M) :
    ∃ m ≤ M, ∃ T ⊆ syndrome (e m), Undetected (bdMatrix n L 0) T ∧
      NoCut (qubitGraph (bdMatrix n L 0)) T ∧ L - 1 ≤ T.card := by
  by_contra hcon
  push Not at hcon
  have hsmall : ∀ m ≤ M, SmallClusters (L - 1) (e m) := fun m hm T hT h1 h2 => hcon m hm T hT h1 h2
  have hL := NeZero.pos L
  have key : ∀ m ≤ M, ∃ b, bdMatrix n L 2 *ᵥ b = residual (e 0) + residual (e m) := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨0, by rw [mulVec_zero, bits_add_self]⟩
    | succ m ih =>
      intro hm
      obtain ⟨b, hb⟩ := ih (by omega)
      obtain ⟨f, hf⟩ := he m (by omega)
      obtain ⟨b', hb'⟩ := residual_flip (by omega : L - 1 < L) (hsmall m (by omega))
        (hf ▸ hsmall (m + 1) hm)
      refine ⟨b + b', ?_⟩
      rw [mulVec_add, hb, hb', hf, add_assoc, ← add_assoc (residual (e m)), bits_add_self,
        zero_add]
  obtain ⟨b, hb⟩ := key M le_rfl
  rw [residual_of_closed h0, residual_of_closed hM] at hb
  exact hne ⟨b, hb⟩

end TorusCells

namespace FourDToric

open TorusCells ThermalChecks

variable {L : ℕ} [NeZero L]

/-- **The barrier of the four-dimensional toric code.** Every path of single `X`-type flips
between two different logical classes reaches an energy of at least `2J(L - 1)` above the start.
Such paths exist: `exists_path_flat`. Compare `exists_path_energy_le`, where `4J` is enough. -/
theorem exists_energy_ge_X {J : ℝ} (hJ : 0 ≤ J) {M : ℕ} {e : ℕ → Face L → ZMod 2}
    (he : IsFlipPath M e) (h0 : (code L).HZ *ᵥ e 0 = 0) (hM : (code L).HZ *ᵥ e M = 0)
    (hne : e 0 + e M ∉ CSSCode.rowSpace (code L).HX) :
    ∃ m ≤ M, energy (code L).HZ J (e 0) + 2 * J * (L - 1) ≤ energy (code L).HZ J (e m) := by
  obtain ⟨m, hm, T, hT, -, -, hcard⟩ := exists_large_cluster_of_path he h0 hM
    fun h => hne (mem_rowSpace_HX.2 h)
  refine ⟨m, hm, ?_⟩
  have h1 : (L : ℝ) - 1 ≤ (binSupp ((code L).HZ *ᵥ e m)).card := by
    have h2 : L - 1 ≤ (binSupp ((code L).HZ *ᵥ e m)).card := hcard.trans (card_le_card hT)
    have h3 : (L : ℝ) ≤ (binSupp ((code L).HZ *ᵥ e m)).card + 1 := by exact_mod_cast (by omega)
    linarith
  have h4 : (binSupp ((code L).HZ *ᵥ e 0)).card = 0 := by rw [h0]; simp [binSupp]
  rw [energy_eq, energy_eq, h4, Nat.cast_zero]
  nlinarith [mul_le_mul_of_nonneg_left h1 hJ]

/-- **The barrier for `Z`-type errors.** The statement of `exists_energy_ge_X` with the roles of
edges and cubes exchanged. Such paths exist: `exists_path_flat_dual`. -/
theorem exists_energy_ge_Z {J : ℝ} (hJ : 0 ≤ J) {M : ℕ} {e : ℕ → Face L → ZMod 2}
    (he : IsFlipPath M e) (h0 : (code L).HX *ᵥ e 0 = 0) (hM : (code L).HX *ᵥ e M = 0)
    (hne : e 0 + e M ∉ CSSCode.rowSpace (code L).HZ) :
    ∃ m ≤ M, energy (code L).HX J (e 0) + 2 * J * (L - 1) ≤ energy (code L).HX J (e m) := by
  have hE : ∀ x : Face L → ZMod 2, energy (code L).HX J x = energy (code L).HZ J (x ∘ dualFace) :=
    fun x => by
      rw [energy, energy, ← HX_mulVec_dual]
      exact congrArg _ (Equiv.sum_comp dualEdge fun c => spin (((code L).HX *ᵥ x) c)).symm
  have hclosed : ∀ x : Face L → ZMod 2, (code L).HX *ᵥ x = 0 →
      (code L).HZ *ᵥ (x ∘ dualFace) = 0 := fun x hx => by rw [← HX_mulVec_dual, hx]; rfl
  obtain ⟨m, hm, h⟩ := exists_energy_ge_X hJ (M := M) (e := fun m => e m ∘ dualFace)
    (fun m hm => by
      obtain ⟨f, hf⟩ := he m hm
      refine ⟨dualFace.symm f, ?_⟩
      funext f'
      simp [hf, Pi.single_apply, Equiv.eq_symm_apply])
    (hclosed _ h0) (hclosed _ hM) fun h => hne (mem_rowSpace_HZ.2 h)
  exact ⟨m, hm, by rw [hE, hE]; exact h⟩

/-- Paths as in `exists_energy_ge_X` exist: single flips lead from no error to each of the `63`
nontrivial sums of flat tori, which violate no check by `HZ_mulVec_flat`. -/
theorem exists_path_flat {w : Pair → ZMod 2} (hw : w ≠ 0) :
    ∃ M e, IsFlipPath M e ∧ e 0 = 0 ∧ e M = flat L w ∧
      flat L w ∉ CSSCode.rowSpace (code L).HX := by
  obtain ⟨M, e, he, h0, hM⟩ := exists_isFlipPath (flat L w)
  refine ⟨M, e, he, h0, hM, fun h => hw ?_⟩
  refine (existsUnique_flat (L := L) (c := 0) (mulVec_zero _)).unique (by rwa [zero_add]) ?_
  have h1 : flat L (0 : Pair → ZMod 2) = 0 := by funext f; simp [flat]
  rw [h1, add_zero]
  exact Submodule.zero_mem _

/-- Paths as in `exists_energy_ge_Z` exist: single flips lead from no error to the dual of each of
the `63` nontrivial sums of flat tori. It violates no check and is not a stabilizer. -/
theorem exists_path_flat_dual {w : Pair → ZMod 2} (hw : w ≠ 0) :
    ∃ M e, IsFlipPath M e ∧ e 0 = 0 ∧ e M = flat L w ∘ dualFace ∧
      (code L).HX *ᵥ (flat L w ∘ dualFace) = 0 ∧
      flat L w ∘ dualFace ∉ CSSCode.rowSpace (code L).HZ := by
  have hinv : (flat L w ∘ dualFace) ∘ dualFace = flat L w := funext fun f =>
    congrArg (flat L w) (dualFace.left_inv f : dualFace (dualFace f) = f)
  obtain ⟨M, e, he, h0, hM⟩ := exists_isFlipPath (flat L w ∘ dualFace)
  refine ⟨M, e, he, h0, hM, ?_, fun h => ?_⟩
  · refine dualEdge.surjective.injective_comp_right ?_
    change ((code L).HX *ᵥ (flat L w ∘ dualFace)) ∘ dualEdge = 0
    rw [HX_mulVec_dual, hinv, HZ_mulVec_flat]
  · obtain ⟨-, -, -, -, -, h1⟩ := exists_path_flat (L := L) hw
    rw [mem_rowSpace_HZ, hinv] at h
    exact h1 h

end FourDToric

end SKEFTHawking.FaultTolerance
