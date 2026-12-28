/-
Matching thresholds for the toric code without circuit noise.

The path count of `MatchingThreshold` applied to the two simpler noise models of this
directory. Every qubit lies in two checks of each type, so qubits, and with repeated
measurement also flipped bits, are the edges of a graph.

* `toric_measure_matching_failure_le`: local stochastic noise on the qubits and one
  perfect measurement, `p₀ = 1/(4·3²) = 1/36`. `ToricCodeThreshold` has
  `1/(10e)² ≈ 1.35 × 10⁻³`.
* `toric_measure_repeated_matching_failure_le`: `T` rounds in which measured bits flip
  too, then a perfect one, `p₀ = 1/(4·5²) = 1/100`. `RepeatedMeasurementThreshold` has
  `1/(18e)² ≈ 4.17 × 10⁻⁴`.

Both hold for every code whose qubits lie in two checks
(`measure_graph_decodingFailure_le`, `measure_graph_repeated_decodingFailure_le`). For
independent noise and repeated measurement Dennis, Kitaev, Landahl and Preskill
(arXiv:quant-ph/0110143) obtain `0.0114` with a better count of paths.
-/

import SKEFTHawking.FaultTolerance.ToricCircuitThreshold

namespace SKEFTHawking.FaultTolerance

open Finset Matrix MeasureTheory
open scoped ENNReal NNReal

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
  {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype ι] [DecidableEq ι] in
/-- Local stochastic noise has the same rate for every event. -/
theorem LocalStoch.weighted_one {μ : Measure Ω} {fail : ι → Set Ω} {p : ℝ≥0∞}
    (h : LocalStoch μ fail p) : WeightedLocalStoch μ fail fun _ => ((1 : ℕ) : ℝ≥0∞) * p :=
  fun R => by simpa using h R

omit [Fintype ρ] in
/-- The other edges at a vertex, if each vertex is at most `n` times a first end and
`n` times a second one. -/
theorem card_otherEdges_le {a b : ι → ρ} {n : ℕ}
    (ha : ∀ r, (univ.filter fun i => a i = r).card ≤ n)
    (hb : ∀ r, (univ.filter fun i => b i = r).card ≤ n) {i : ι} {r : ρ}
    (h : a i = r ∨ b i = r) : (otherEdges a b i r).card ≤ 2 * n - 1 := by
  have h1 : otherEdges a b i r = (univ.filter fun i => a i = r ∨ b i = r).erase i := by
    ext j; simp [otherEdges]
  rw [h1, card_erase_of_mem (by simpa using h), filter_or]
  have := (card_union_le (univ.filter fun i => a i = r) (univ.filter fun i => b i = r)).trans
    (Nat.add_le_add (ha r) (hb r))
  omega

omit [Fintype ρ] in
/-- **Matching with perfect measurement.** Every qubit lies in the two checks `a i`
and `b i`, and every check is at most `n` times a first and `n` times a second one.
Local stochastic noise at rate `p < p₀ = 1/(4 (2n - 1)²)` and one perfect measurement
give a wrong outcome with probability at most
`(N/(2n - 1)) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))`, where `N` is the number of qubits. -/
theorem measure_graph_decodingFailure_le {H : Matrix ρ ι (ZMod 2)} {a b : ι → ρ}
    (hH : H = incidence a b) {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ r, (univ.filter fun i => a i = r).card ≤ n)
    (hb : ∀ r, (univ.filter fun i => b i = r).card ≤ n)
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {d : ℕ}
    (hd : ∀ c : ι → ZMod 2, H *ᵥ c = 0 → c ∉ W → d ≤ (binSupp c).card)
    {D : (ρ → ZMod 2) → ι → ZMod 2} (hD : IsMinWeightDecoder H D)
    {μ : Measure Ω} {fail : ι → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : (p : ℝ) < matchingThreshold (2 * n - 1) (2 * n - 1))
    {e : Ω → ι → ZMod 2} (he : ∀ ω i, e ω i ≠ 0 → ω ∈ fail i) :
    μ {ω | e ω + D (H *ᵥ e ω) ∉ W} ≤
      ENNReal.ofReal (Fintype.card ι / (2 * n - 1 : ℕ) *
        (√(p / matchingThreshold (2 * n - 1) (2 * n - 1)) ^ d /
          (1 - √(p / matchingThreshold (2 * n - 1) (2 * n - 1))))) := by
  subst hH
  have hk : 1 ≤ 2 * n - 1 := by omega
  refine (measure_matchingFailure_le (M := 1) hk hk (fun _ => le_rfl)
    (fun i r h => card_otherEdges_le ha hb h)
    (fun i r h => by simpa using card_otherEdges_le ha hb h) hd hloc.weighted_one hp he
    (fun ω => (hD _).1) fun ω c hc => hc ▸ (hD c).2).trans_eq ?_
  have hk' : ((2 * n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * n - 1 ≠ 0)
  congr 2
  push_cast; field_simp; ring

/-- One end of a space-time location in the graph of syndrome changes. -/
def locFst (a : ι → ρ) {T : ℕ} : Loc ι ρ T → Fin (T + 1) × ρ
  | .inl (t, i) => (t, a i)
  | .inr (u, r) => (u.castSucc, r)

/-- The other end. -/
def locSnd (b : ι → ρ) {T : ℕ} : Loc ι ρ T → Fin (T + 1) × ρ
  | .inl (t, i) => (t, b i)
  | .inr (u, r) => (u.succ, r)

omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem historyMatrix_incidence (a b : ι → ρ) (T : ℕ) :
    historyMatrix (incidence a b) T = incidence (locFst a) (locSnd b) := by
  funext ⟨t, r⟩ x
  rcases x with ⟨u, i⟩ | ⟨u, r'⟩
  · by_cases h : u = t <;> simp [historyMatrix, incidence, locFst, locSnd, h]
  · have hu : u.castSucc ≠ u.succ := (Fin.castSucc_lt_succ).ne
    by_cases h : r' = r <;> by_cases h1 : u.castSucc = t <;> by_cases h2 : u.succ = t <;>
      simp_all [historyMatrix, incidence, locFst, locSnd]

omit [DecidableEq ι] in
private theorem card_loc_le {a : ι → ρ} {n T : ℕ} {f : Fin T → Fin (T + 1)}
    (hf : Function.Injective f) (ha : ∀ r, (univ.filter fun i => a i = r).card ≤ n)
    (x : Fin (T + 1) × ρ) :
    (univ.filter fun y : Loc ι ρ T => Sum.elim (fun z : Fin (T + 1) × ι => (z.1, a z.2))
      (fun z : Fin T × ρ => (f z.1, z.2)) y = x).card ≤ n + 1 := by
  rw [card_filter, Fintype.sum_sum_type, ← card_filter, ← card_filter]
  refine Nat.add_le_add ?_ (card_le_one.2 fun y hy z hz => ?_)
  · refine le_trans (card_le_card_of_injOn Prod.snd (fun y hy => ?_) fun y hy z hz h => ?_) (ha x.2)
    · have := (mem_filter.1 hy).2
      simp [← this]
    · have h1 : (y.1, a y.2) = (z.1, a z.2) :=
        (mem_filter.1 hy).2.trans (mem_filter.1 hz).2.symm
      exact Prod.ext (Prod.mk.inj h1).1 h
  · have h1 : (f y.1, y.2) = (f z.1, z.2) :=
      (mem_filter.1 hy).2.trans (mem_filter.1 hz).2.symm
    exact Prod.ext (hf (Prod.mk.inj h1).1) (Prod.mk.inj h1).2

/-- **Matching with repeated faulty measurement.** The setting of
`measure_graph_decodingFailure_le` with `T` faulty rounds and a perfect one. Qubit
errors and flipped bits are local stochastic noise at rate
`p < p₀ = 1/(4 (2n + 1)²)`. The error left by minimum-weight decoding of the record is
wrong with probability at most `(N/(2n + 1)) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))`, where
`N` is the number of space-time locations. -/
theorem measure_graph_repeated_decodingFailure_le {H : Matrix ρ ι (ZMod 2)} {a b : ι → ρ}
    (hH : H = incidence a b) {n T : ℕ}
    (ha : ∀ r, (univ.filter fun i => a i = r).card ≤ n)
    (hb : ∀ r, (univ.filter fun i => b i = r).card ≤ n)
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {d : ℕ}
    (hd : ∀ c : ι → ZMod 2, H *ᵥ c = 0 → c ∉ W → d ≤ (binSupp c).card)
    {D : (Fin (T + 1) → ρ → ZMod 2) → Loc ι ρ T → ZMod 2} (hD : IsMinWeightHistoryDecoder H D)
    {μ : Measure Ω} {fail : Loc ι ρ T → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : (p : ℝ) < matchingThreshold (2 * n + 1) (2 * n + 1))
    {h : Ω → Loc ι ρ T → ZMod 2} (hh : ∀ ω x, h ω x ≠ 0 → ω ∈ fail x) :
    μ {ω | total (h ω) + total (D (record H (h ω))) ∉ W} ≤
      ENNReal.ofReal ((Fintype.card ι * (T + 1) + Fintype.card ρ * T : ℕ) / (2 * n + 1 : ℕ) *
        (√(p / matchingThreshold (2 * n + 1) (2 * n + 1)) ^ d /
          (1 - √(p / matchingThreshold (2 * n + 1) (2 * n + 1))))) := by
  have hM : historyMatrix H T = incidence (locFst a) (locSnd b) := by
    rw [hH, historyMatrix_incidence]
  have h1 : ∀ x, (univ.filter fun y : Loc ι ρ T => locFst a y = x).card ≤ n + 1 := fun x => by
    refine le_of_eq_of_le (congrArg card (filter_congr fun y _ => ?_))
      (card_loc_le (Fin.castSucc_injective T) ha x)
    rcases y with y | y <;> rfl
  have h2 : ∀ x, (univ.filter fun y : Loc ι ρ T => locSnd b y = x).card ≤ n + 1 := fun x => by
    refine le_of_eq_of_le (congrArg card (filter_congr fun y _ => ?_))
      (card_loc_le (Fin.succ_injective T) hb x)
    rcases y with y | y <;> rfl
  have hk : 1 ≤ 2 * n + 1 := by omega
  have hdeg : ∀ (y : Loc ι ρ T) (x : Fin (T + 1) × ρ), (locFst a y = x ∨ locSnd b y = x) →
      (otherEdges (locFst a) (locSnd b) y x).card ≤ 2 * n + 1 := fun y x hyx => by
    have := card_otherEdges_le h1 h2 hyx; omega
  have hmain := measure_matchingFailure_le (W := W.comap total) (M := 1) hk hk (fun _ => le_rfl)
    hdeg (fun y x hyx => by simpa using hdeg y x hyx)
    (fun x hx hxW => by
      rw [← hM] at hx
      exact (hd _ (mulVec_total_eq_zero hx) hxW).trans (card_binSupp_total_le x))
    hloc.weighted_one hp hh (c := fun ω => D (record H (h ω)))
    (fun ω => by rw [← hM]; exact (record_eq_iff H _ _).1 (hD _).1)
    fun ω c hc => by
      rw [← hM] at hc
      rw [← (record_eq_iff H _ _).2 hc]; exact (hD c).2
  have hcard : Fintype.card (Loc ι ρ T) = Fintype.card ι * (T + 1) + Fintype.card ρ * T := by
    simp [mul_comm]
  rw [hcard] at hmain
  refine (le_of_eq ?_).trans (hmain.trans_eq ?_)
  · congr 1; ext ω; simp only [Set.mem_ofPred_eq, Submodule.mem_comap, map_add]
  · have hk' : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    congr 2
    push_cast at hk' ⊢; field_simp; ring

/-! ### The toric code -/

namespace ToricCode

variable {L : ℕ} [NeZero L]

private theorem faceMatrix_incidence [Fact (1 < L)] :
    (code L).HZ = incidence (xSchedule (L := L)).fst xSchedule.snd :=
  funext fun r => funext fun i => (xSchedule (L := L)).H_eq r i

private theorem starMatrix_incidence [Fact (1 < L)] :
    (code L).HX = incidence (zSchedule (L := L)).fst zSchedule.snd :=
  funext fun r => funext fun i => (zSchedule (L := L)).H_eq r i

private theorem card_edge : (Fintype.card (Edge L) : ℝ) = 2 * (L : ℝ) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
  push_cast; ring

private theorem card_site : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by
  rw [Fintype.card_prod, ZMod.card]
  push_cast; ring

/-- **Toric code with perfect measurement, by matching.** Local stochastic noise at
rate `p < p₀ = 1/36` on the edges, `L ≥ 2`, gives a wrong outcome with probability at
most `(4/3) L² (p/p₀)^(L/2) / (1 - (p/p₀)^(1/2))`. -/
theorem toric_measure_matching_failure_le (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    {DX DZ : (Site L → ZMod 2) → Edge L → ZMod 2}
    (hDX : IsMinWeightDecoder (code L).HZ DX) (hDZ : IsMinWeightDecoder (code L).HX DZ)
    {μ : Measure Ω} {fail : Edge L → Set Ω} {p : ℝ≥0}
    (hloc : LocalStoch μ fail p) (hp : (p : ℝ) < 1 / 36)
    {eX eZ : Ω → Edge L → ZMod 2} (heX : ∀ ω i, eX ω i ≠ 0 → ω ∈ fail i)
    (heZ : ∀ ω i, eZ ω i ≠ 0 → ω ∈ fail i) :
    μ {ω | (code L).LogicalFailure DX DZ (eX ω) (eZ ω)} ≤
      ENNReal.ofReal (4 / 3 * (L : ℝ) ^ 2 *
        (√(p / (1 / 36)) ^ L / (1 - √(p / (1 / 36))))) := by
  have : Fact (1 < L) := ⟨hL⟩
  have h36 : matchingThreshold (2 * 2 - 1) (2 * 2 - 1) = 1 / 36 := by
    norm_num [matchingThreshold]
  have h1 := measure_graph_decodingFailure_le faceMatrix_incidence one_le_two
    xSchedule.card_fst_le xSchedule.card_snd_le (distanceAtLeast L).1 hDX hloc (h36 ▸ hp) heX
  have h2 := measure_graph_decodingFailure_le starMatrix_incidence one_le_two
    zSchedule.card_fst_le zSchedule.card_snd_le (distanceAtLeast L).2 hDZ hloc (h36 ▸ hp) heZ
  rw [h36, card_edge] at h1 h2
  have hx1 : √((p : ℝ) / (1 / 36)) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by norm_num)]; exact hp
  have hq : 0 ≤ √((p : ℝ) / (1 / 36)) ^ L / (1 - √((p : ℝ) / (1 / 36))) :=
    div_nonneg (by positivity) (by linarith)
  refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hq) (mul_nonneg (by positivity) hq)]
  congr 1; push_cast; ring

/-- **Toric code with repeated faulty measurement, by matching.** `T` faulty rounds and
a perfect one, with local stochastic noise at rate `p < p₀ = 1/100` on qubits and
measured bits, `L ≥ 2`, give a wrong outcome with probability at most
`(2/5) (3T + 2) L² (p/p₀)^(L/2) / (1 - (p/p₀)^(1/2))`. -/
theorem toric_measure_repeated_matching_failure_le (L : ℕ) [NeZero L] (hL : 2 ≤ L) {T : ℕ}
    {DX DZ : (Fin (T + 1) → Site L → ZMod 2) → Loc (Edge L) (Site L) T → ZMod 2}
    (hDX : IsMinWeightHistoryDecoder (code L).HZ DX)
    (hDZ : IsMinWeightHistoryDecoder (code L).HX DZ)
    {μ : Measure Ω} {fail : Loc (Edge L) (Site L ⊕ Site L) T → Set Ω} {p : ℝ≥0}
    (hloc : LocalStoch μ fail p) (hp : (p : ℝ) < 1 / 100)
    {hX hZ : Ω → Loc (Edge L) (Site L) T → ZMod 2}
    (hXq : ∀ ω y, hX ω (.inl y) ≠ 0 → ω ∈ fail (.inl y))
    (hXf : ∀ ω t r, hX ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inr r)))
    (hZq : ∀ ω y, hZ ω (.inl y) ≠ 0 → ω ∈ fail (.inl y))
    (hZf : ∀ ω t r, hZ ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inl r))) :
    μ {ω | (code L).RepeatedFailure DX DZ (hX ω) (hZ ω)} ≤
      ENNReal.ofReal (2 / 5 * (3 * T + 2) * (L : ℝ) ^ 2 *
        (√(p / (1 / 100)) ^ L / (1 - √(p / (1 / 100))))) := by
  have : Fact (1 < L) := ⟨hL⟩
  have h100 : matchingThreshold (2 * 2 + 1) (2 * 2 + 1) = 1 / 100 := by
    norm_num [matchingThreshold]
  let fX : Loc (Edge L) (Site L) T → Loc (Edge L) (Site L ⊕ Site L) T :=
    Sum.map id (Prod.map id .inr)
  let fZ : Loc (Edge L) (Site L) T → Loc (Edge L) (Site L ⊕ Site L) T :=
    Sum.map id (Prod.map id .inl)
  have hfX : Function.Injective fX :=
    Function.injective_id.sumMap (Function.injective_id.prodMap Sum.inr_injective)
  have hfZ : Function.Injective fZ :=
    Function.injective_id.sumMap (Function.injective_id.prodMap Sum.inl_injective)
  have h1 := measure_graph_repeated_decodingFailure_le faceMatrix_incidence
    xSchedule.card_fst_le xSchedule.card_snd_le (distanceAtLeast L).1 hDX
    (hloc.comp_injective hfX) (h100 ▸ hp) (h := hX) (by
      rintro ω (y | ⟨t, r⟩) hne
      exacts [hXq ω y hne, hXf ω t r hne])
  have h2 := measure_graph_repeated_decodingFailure_le starMatrix_incidence
    zSchedule.card_fst_le zSchedule.card_snd_le (distanceAtLeast L).2 hDZ
    (hloc.comp_injective hfZ) (h100 ▸ hp) (h := hZ) (by
      rintro ω (y | ⟨t, r⟩) hne
      exacts [hZq ω y hne, hZf ω t r hne])
  have hx1 : √((p : ℝ) / (1 / 100)) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by norm_num)]; exact hp
  have hq : 0 ≤ √((p : ℝ) / (1 / 100)) ^ L / (1 - √((p : ℝ) / (1 / 100))) :=
    div_nonneg (by positivity) (by linarith)
  rw [h100] at h1 h2
  refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hq) (mul_nonneg (by positivity) hq)]
  congr 1; push_cast; rw [card_edge, card_site]; ring

end ToricCode

end SKEFTHawking.FaultTolerance
