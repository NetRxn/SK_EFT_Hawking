/-
A noise threshold for CSS codes of bounded degree with repeated, faulty
syndrome measurement.

Setting. A code is stored for `T` rounds of faulty syndrome measurement
followed by one perfect round. New qubit errors arrive before each round, and
each measured bit of a faulty round may be flipped. The decoder sees the whole
record of measured syndromes, takes a history of qubit errors and flips of
smallest total weight that explains it, and applies the product of the qubit
errors in that history. The records of the two check types are decoded
separately. All qubit errors and all flips together are local stochastic noise
at rate `p`.

Method. Put qubit errors and flips on one set of `n(T+1) + |ρ|T` space-time
locations. The change of the syndrome between consecutive rounds is a check
matrix on these locations (`historyMatrix`), with checks of weight at most
`w + 2` and at most `max c 2` checks per location. A history with no visible
syndrome whose total qubit error is a nontrivial logical operator has weight at
least `d`, because the total has. So `measure_decodingFailure_le` applies to
space-time as it stands.

* `CSSCode.measure_repeated_failure_le`: the failure probability is at most
  `((2n(T+1) + (|ρ|+|ρ'|)T) / k) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))` with
  `p₀ = 1/(2ek)²` and `max c 2 · (w+1) ≤ k + 1`.
* `ToricCode.toric_measure_repeated_failure_le`: the toric code, with
  `p₀ = 1/(18e)² > 4.17 × 10⁻⁴`.
* `ToricCode.exists_forall_toric_repeated_failure_le`: below that rate the
  failure probability tends to zero with `L`, for any number of rounds up to
  `b^L` with `b (p/p₀)^(1/2) < 1`.

Sources. Kovalev and Pryadko (arXiv:1208.2317) sketch this extension for
independent noise and state the same constant, `[2e(z' - 1)]⁻²` with
`z' = c(w+1)`. Gottesman (arXiv:1310.2984) treats local stochastic noise with
separate rates and also shows that the error left after a faulty last round is
local stochastic, which is not done here. For the toric code with independent
noise, Dennis, Kitaev, Landahl and Preskill (arXiv:quant-ph/0110143) obtain a
lower bound of `0.0114`, about 27 times larger, by counting self-avoiding walks.

`ToricMatchingThreshold` has a better constant for the toric code. Faults inside the
circuits that measure the checks are in `CircuitNoiseThreshold`. Not covered: a faulty
last round, efficient decoding.
-/

import SKEFTHawking.FaultTolerance.ToricCodeThreshold

namespace SKEFTHawking.FaultTolerance

open Finset Matrix MeasureTheory
open scoped ENNReal NNReal

variable {ι ρ ρ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {T : ℕ}

/-! ### Histories -/

/-- Space-time locations: qubit `i` before round `t`, for the `T` faulty rounds
and the perfect last one, and the measured bit of check `r` in faulty round `t`. -/
abbrev Loc (ι ρ : Type*) (T : ℕ) := (Fin (T + 1) × ι) ⊕ (Fin T × ρ)

/-- The error accumulated on the qubits up to and including round `t`. -/
def accumulated (h : Loc ι ρ T → ZMod 2) (t : Fin (T + 1)) : ι → ZMod 2 :=
  fun i => ∑ u ∈ Iic t, h (.inl (u, i))

/-- The flips of round `t`: none in the last round. -/
def flips (h : Loc ι ρ T → ZMod 2) (t : Fin (T + 1)) : ρ → ZMod 2 :=
  Fin.lastCases (motive := fun _ => ρ → ZMod 2) 0 (fun u r => h (.inr (u, r))) t

/-- The measured syndromes: the syndrome of the accumulated error, with flips. -/
def record (H : Matrix ρ ι (ZMod 2)) (h : Loc ι ρ T → ZMod 2) (t : Fin (T + 1)) : ρ → ZMod 2 :=
  H *ᵥ accumulated h t + flips h t

/-- `D` maps every record to a history with the same record and at most the
weight of every history with that record. -/
def IsMinWeightHistoryDecoder (H : Matrix ρ ι (ZMod 2))
    (D : (Fin (T + 1) → ρ → ZMod 2) → Loc ι ρ T → ZMod 2) : Prop :=
  ∀ h : Loc ι ρ T → ZMod 2, record H (D (record H h)) = record H h ∧
    (binSupp (D (record H h))).card ≤ (binSupp h).card

/-- The check matrix of the changes of the syndrome between rounds; row `0` is the
first syndrome itself. -/
def historyMatrix (H : Matrix ρ ι (ZMod 2)) (T : ℕ) :
    Matrix (Fin (T + 1) × ρ) (Loc ι ρ T) (ZMod 2) := fun s x =>
  match x with
  | .inl (u, i) => if u = s.1 then H s.2 i else 0
  | .inr (u, r) => if r = s.2 ∧ (u.castSucc = s.1 ∨ u.succ = s.1) then 1 else 0

omit [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] in
@[simp] theorem flips_castSucc (h : Loc ι ρ T → ZMod 2) (u : Fin T) (r : ρ) :
    flips h u.castSucc r = h (.inr (u, r)) := by simp [flips]

omit [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] in
@[simp] theorem flips_last (h : Loc ι ρ T → ZMod 2) : flips h (Fin.last T) = 0 := by
  simp [flips]

omit [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] in
theorem accumulated_zero (h : Loc ι ρ T → ZMod 2) :
    accumulated h 0 = fun i => h (.inl (0, i)) := by
  funext i
  have : (Iic (0 : Fin (T + 1))) = {0} := by ext u; simp
  simp [accumulated, this]

omit [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] in
theorem accumulated_succ (h : Loc ι ρ T → ZMod 2) (u : Fin T) :
    accumulated h u.succ = accumulated h u.castSucc + fun i => h (.inl (u.succ, i)) := by
  funext i
  have h2 : Iic u.succ = insert u.succ (Iic u.castSucc) := by
    ext v
    simp only [mem_Iic, mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    omega
  have h3 : u.succ ∉ Iic u.castSucc := by simp [Fin.le_def]
  simp only [accumulated, Pi.add_apply]
  rw [h2, sum_insert h3, add_comm]

omit [DecidableEq ι] in
theorem historyMatrix_mulVec (H : Matrix ρ ι (ZMod 2)) (h : Loc ι ρ T → ZMod 2)
    (t : Fin (T + 1)) (r : ρ) :
    (historyMatrix H T *ᵥ h) (t, r) = (H *ᵥ fun i => h (.inl (t, i))) r +
      ∑ u : Fin T, if u.castSucc = t ∨ u.succ = t then h (.inr (u, r)) else 0 := by
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  · rw [sum_eq_single t (fun u _ hu => sum_eq_zero fun i _ => by simp [historyMatrix, hu])
      (by simp)]
    simp [historyMatrix]
  · refine sum_congr rfl fun u _ => ?_
    rw [sum_eq_single r (fun r' _ hr => by simp [historyMatrix, hr]) (by simp)]
    simp [historyMatrix]

omit [DecidableEq ι] in
theorem historyMatrix_mulVec_zero (H : Matrix ρ ι (ZMod 2)) (h : Loc ι ρ T → ZMod 2) (r : ρ) :
    (historyMatrix H T *ᵥ h) (0, r) = record H h 0 r := by
  rw [historyMatrix_mulVec, record, Pi.add_apply, accumulated_zero]
  congr 1
  cases T with
  | zero => simpa using (congrFun (flips_last h) r).symm
  | succ T =>
    rw [sum_eq_single 0 (fun u _ hu => ?_) (by simp)]
    · simpa using (flips_castSucc h 0 r).symm
    · rw [ite_eq_right]
      rintro (h2 | h2)
      · exact hu (Fin.castSucc_injective _ h2)
      · exact Fin.succ_ne_zero u h2

omit [DecidableEq ι] in
theorem historyMatrix_mulVec_succ (H : Matrix ρ ι (ZMod 2)) (h : Loc ι ρ T → ZMod 2)
    (u : Fin T) (r : ρ) :
    (historyMatrix H T *ᵥ h) (u.succ, r) = record H h u.succ r + record H h u.castSucc r := by
  have h4 : (∑ v : Fin T, if v.castSucc = u.succ ∨ v.succ = u.succ then h (.inr (v, r)) else 0) =
      flips h u.succ r + flips h u.castSucc r := by
    have h5 : ∀ v : Fin T, (if v.castSucc = u.succ ∨ v.succ = u.succ then h (.inr (v, r)) else 0) =
        (if v.castSucc = u.succ then h (.inr (v, r)) else 0) +
          if v = u then h (.inr (v, r)) else 0 := by
      intro v
      by_cases h6 : v = u
      · subst h6
        have : v.castSucc ≠ v.succ := (Fin.castSucc_lt_succ).ne
        simp [this]
      · simp [h6]
    rw [sum_congr rfl fun v _ => h5 v, sum_add_distrib, flips_castSucc]
    congr 1
    · induction hs : u.succ using Fin.lastCases with
      | last =>
        rw [flips_last]
        exact sum_eq_zero fun v _ => ite_eq_right (Fin.castSucc_lt_last v).ne
      | cast v =>
        rw [flips_castSucc]
        simp [Fin.castSucc_inj]
    · simp
  rw [historyMatrix_mulVec, h4, record, record, accumulated_succ, mulVec_add]
  simp only [Pi.add_apply]
  linear_combination (-1 : ZMod 2) * CharTwo.add_self_eq_zero ((H *ᵥ accumulated h u.castSucc) r)

omit [DecidableEq ι] in
/-- Two histories have the same record when their syndrome changes agree. -/
theorem record_eq_iff (H : Matrix ρ ι (ZMod 2)) (h h' : Loc ι ρ T → ZMod 2) :
    record H h = record H h' ↔ historyMatrix H T *ᵥ h = historyMatrix H T *ᵥ h' := by
  constructor
  · intro hr
    funext ⟨t, r⟩
    induction t using Fin.cases with
    | zero => rw [historyMatrix_mulVec_zero, historyMatrix_mulVec_zero, hr]
    | succ u => rw [historyMatrix_mulVec_succ, historyMatrix_mulVec_succ, hr]
  · intro hm
    have key : ∀ t : Fin (T + 1), record H h t = record H h' t := by
      intro t
      induction t using Fin.induction with
      | zero =>
        funext r
        rw [← historyMatrix_mulVec_zero, ← historyMatrix_mulVec_zero, hm]
      | succ u ih =>
        funext r
        have h1 := congrFun hm (u.succ, r)
        rw [historyMatrix_mulVec_succ, historyMatrix_mulVec_succ, ih] at h1
        exact add_right_cancel h1
    exact funext key

/-! ### The logical action of a history -/

/-- The total qubit error of a history. -/
def total : (Loc ι ρ T → ZMod 2) →ₗ[ZMod 2] ι → ZMod 2 where
  toFun h i := ∑ t, h (.inl (t, i))
  map_add' h h' := by funext i; simp [sum_add_distrib]
  map_smul' a h := by funext i; simp [mul_sum]

omit [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] in
theorem total_eq_accumulated (h : Loc ι ρ T → ZMod 2) :
    total h = accumulated h (Fin.last T) := by
  funext i
  have : Iic (Fin.last T) = univ := by ext t; simp [Fin.le_last]
  simp [total, accumulated, this]

omit [DecidableEq ι] in
/-- A history without visible syndrome has a total error without syndrome. -/
theorem mulVec_total_eq_zero {H : Matrix ρ ι (ZMod 2)} {h : Loc ι ρ T → ZMod 2}
    (hh : historyMatrix H T *ᵥ h = 0) : H *ᵥ total h = 0 := by
  have h1 : record H h = record H (0 : Loc ι ρ T → ZMod 2) :=
    (record_eq_iff H h 0).2 (by rw [hh, mulVec_zero])
  have h2 := congrFun h1 (Fin.last T)
  have h3 : accumulated (0 : Loc ι ρ T → ZMod 2) (Fin.last T) = 0 := by
    funext i; simp [accumulated]
  rw [record, record, flips_last, flips_last, h3, mulVec_zero, add_zero, add_zero] at h2
  rw [total_eq_accumulated, h2]

omit [DecidableEq ι] [DecidableEq ρ] in
/-- The total error has at most the weight of the history. -/
theorem card_binSupp_total_le (h : Loc ι ρ T → ZMod 2) :
    (binSupp (total h)).card ≤ (binSupp h).card := by
  classical
  have h1 : binSupp (total h) ⊆
      (binSupp h).biUnion fun x => x.elim (fun y => {y.2}) fun _ => ∅ := by
    intro i hi
    have hi' : total h i ≠ 0 := mem_binSupp.1 hi
    change ∑ t, h (.inl (t, i)) ≠ 0 at hi'
    obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero hi'
    exact mem_biUnion.2 ⟨.inl (t, i), mem_binSupp.2 ht, by simp⟩
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ 1 fun x _ => ?_).trans_eq
    (mul_one _))
  rcases x with x | x <;> simp

/-! ### Degree -/

omit [DecidableEq ι] in
/-- A check on the syndrome change sees one round of qubits and the flips before
and after it. -/
theorem historyMatrix_row_card {H : Matrix ρ ι (ZMod 2)} {w : ℕ}
    (hrow : ∀ r, (univ.filter fun i => H r i ≠ 0).card ≤ w) (s : Fin (T + 1) × ρ) :
    (univ.filter fun x => historyMatrix H T s x ≠ 0).card ≤ w + 2 := by
  classical
  obtain ⟨t, r⟩ := s
  have h1 : (univ.filter fun x : Loc ι ρ T => historyMatrix H T (t, r) x ≠ 0) ⊆
      ((univ.filter fun i => H r i ≠ 0).image fun i => .inl (t, i)) ∪
        ((univ.filter fun u : Fin T => u.castSucc = t).image (fun u => .inr (u, r)) ∪
          (univ.filter fun u : Fin T => u.succ = t).image fun u => .inr (u, r)) := by
    rintro (⟨u, i⟩ | ⟨u, r'⟩) hx
    · have hx' := (mem_filter.1 hx).2
      by_cases hu : u = t
      · subst hu
        simp only [historyMatrix, ite_true] at hx'
        exact mem_union_left _ (mem_image.2 ⟨i, by simpa using hx', rfl⟩)
      · simp [historyMatrix, hu] at hx'
    · have hx' := (mem_filter.1 hx).2
      simp only [historyMatrix, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hx'
      obtain ⟨rfl, hu⟩ := hx'
      refine mem_union_right _ (mem_union.2 (hu.imp (fun hu => ?_) fun hu => ?_)) <;>
        exact mem_image.2 ⟨u, by simpa using hu, rfl⟩
  have h2 : (univ.filter fun u : Fin T => u.castSucc = t).card ≤ 1 :=
    card_le_one.2 fun a ha b hb => Fin.castSucc_injective _
      ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
  have h3 : (univ.filter fun u : Fin T => u.succ = t).card ≤ 1 :=
    card_le_one.2 fun a ha b hb => Fin.succ_injective _
      ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
  calc _ ≤ _ := card_le_card h1
    _ ≤ w + (1 + 1) := (card_union_le _ _).trans (add_le_add (card_image_le.trans (hrow r))
        ((card_union_le _ _).trans (add_le_add (card_image_le.trans h2) (card_image_le.trans h3))))

omit [Fintype ι] [DecidableEq ι] in
/-- A qubit error is seen by the checks of the code in one round, a flip by its
own check in two. -/
theorem historyMatrix_col_card {H : Matrix ρ ι (ZMod 2)} {c : ℕ}
    (hcol : ∀ i, (univ.filter fun r => H r i ≠ 0).card ≤ c) (x : Loc ι ρ T) :
    (univ.filter fun s => historyMatrix H T s x ≠ 0).card ≤ max c 2 := by
  classical
  rcases x with ⟨u, i⟩ | ⟨u, r⟩
  · refine le_trans (card_le_card (t := (univ.filter fun r => H r i ≠ 0).image fun r => (u, r))
      ?_) (card_image_le.trans ((hcol i).trans (le_max_left _ _)))
    rintro ⟨t, r⟩ hs
    have hs' := (mem_filter.1 hs).2
    by_cases hu : u = t
    · subst hu
      simp only [historyMatrix, ite_true] at hs'
      exact mem_image.2 ⟨r, by simpa using hs', rfl⟩
    · simp [historyMatrix, hu] at hs'
  · refine le_trans (card_le_card (t := {(u.castSucc, r), (u.succ, r)}) ?_)
      (card_le_two.trans (le_max_right _ _))
    rintro ⟨t, r'⟩ hs
    have hs' := (mem_filter.1 hs).2
    simp only [historyMatrix, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hs'
    obtain ⟨rfl, rfl | rfl⟩ := hs' <;> simp

/-! ### Threshold -/

omit [DecidableEq ι] in
/-- A minimum-weight decoder of records exists. -/
theorem exists_isMinWeightHistoryDecoder (H : Matrix ρ ι (ZMod 2)) (T : ℕ) :
    ∃ D : (Fin (T + 1) → ρ → ZMod 2) → Loc ι ρ T → ZMod 2, IsMinWeightHistoryDecoder H D := by
  classical
  obtain ⟨D, hD⟩ := exists_isMinWeightDecoder (historyMatrix H T)
  let pre : (Fin (T + 1) → ρ → ZMod 2) → Loc ι ρ T → ZMod 2 := fun σ =>
    if hσ : ∃ h, record H h = σ then hσ.choose else 0
  have hpre : ∀ h : Loc ι ρ T → ZMod 2, record H (pre (record H h)) = record H h := fun h => by
    have hσ : ∃ h' : Loc ι ρ T → ZMod 2, record H h' = record H h := ⟨h, rfl⟩
    simp only [pre, dite_eq_left hσ]
    exact hσ.choose_spec
  refine ⟨fun σ => D (historyMatrix H T *ᵥ pre σ), fun h => ?_⟩
  have h1 := (record_eq_iff H _ _).1 (hpre h)
  simp only [h1]
  exact ⟨(record_eq_iff H _ _).2 (hD h).1, (hD h).2⟩

/-- A minimum-weight decoder of records is a minimum-weight decoder of syndrome
changes. -/
private theorem exists_decoder_of_history {H : Matrix ρ ι (ZMod 2)}
    {D : (Fin (T + 1) → ρ → ZMod 2) → Loc ι ρ T → ZMod 2} (hD : IsMinWeightHistoryDecoder H D) :
    ∃ D', IsMinWeightDecoder (historyMatrix H T) D' ∧
      ∀ h, D' (historyMatrix H T *ᵥ h) = D (record H h) := by
  classical
  let pre : (Fin (T + 1) × ρ → ZMod 2) → Loc ι ρ T → ZMod 2 := fun s =>
    if hs : ∃ h, historyMatrix H T *ᵥ h = s then hs.choose else 0
  have key : ∀ h : Loc ι ρ T → ZMod 2,
      record H (pre (historyMatrix H T *ᵥ h)) = record H h := fun h => by
    have hs : ∃ h' : Loc ι ρ T → ZMod 2, historyMatrix H T *ᵥ h' = historyMatrix H T *ᵥ h :=
      ⟨h, rfl⟩
    simp only [pre, dite_eq_left hs]
    exact (record_eq_iff H _ _).2 hs.choose_spec
  refine ⟨fun s => D (record H (pre s)), fun h => ?_, fun h => by simp only [key]⟩
  simp only [key]
  exact ⟨(record_eq_iff H _ _).1 (hD h).1, (hD h).2⟩

variable {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype ι] [DecidableEq ι] in
/-- Local stochastic noise restricted to some of the locations. -/
theorem LocalStoch.comp_injective {κ : Type*} {μ : Measure Ω} {fail : ι → Set Ω} {p : ℝ≥0∞}
    (h : LocalStoch μ fail p) {f : κ → ι} (hf : Function.Injective f) :
    LocalStoch μ (fail ∘ f) p := fun R => by
  classical
  have h1 := h (R.image f)
  rwa [set_biInter_finset_image, card_image_of_injective _ hf] at h1

/-- **Threshold for one check matrix with repeated measurement.** The checks of
`H` have weight at most `w`, every qubit lies in at most `c` of them, and
`max c 2 · (w+1) ≤ k + 1`. After `T` faulty rounds and a perfect one, the error
left by minimum-weight decoding of the record is outside `W` with probability
at most `(N/k) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))`, where `N = n(T+1) + |ρ|T` is
the number of space-time locations and `p₀ = 1/(2ek)²`. -/
theorem measure_repeated_decodingFailure_le {H : Matrix ρ ι (ZMod 2)}
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {d w c k : ℕ} (hk : 1 ≤ k)
    (hwc : max c 2 * (w + 1) ≤ k + 1)
    (hrow : ∀ r, (univ.filter fun i => H r i ≠ 0).card ≤ w)
    (hcol : ∀ i, (univ.filter fun r => H r i ≠ 0).card ≤ c)
    (hd : ∀ x : ι → ZMod 2, H *ᵥ x = 0 → x ∉ W → d ≤ (binSupp x).card)
    {D : (Fin (T + 1) → ρ → ZMod 2) → Loc ι ρ T → ZMod 2} (hD : IsMinWeightHistoryDecoder H D)
    {μ : Measure Ω} {fail : Loc ι ρ T → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : (p : ℝ) < clusterThreshold k)
    {h : Ω → Loc ι ρ T → ZMod 2} (hh : ∀ ω x, h ω x ≠ 0 → ω ∈ fail x) :
    μ {ω | total (h ω) + total (D (record H (h ω))) ∉ W} ≤
      ENNReal.ofReal ((Fintype.card ι * (T + 1) + Fintype.card ρ * T : ℕ) / k *
        (√(p / clusterThreshold k) ^ d / (1 - √(p / clusterThreshold k)))) := by
  classical
  obtain ⟨D', hD', hDD'⟩ := exists_decoder_of_history hD
  have hdeg : ∀ x, (qubitGraph (historyMatrix H T)).degree x ≤ k + 1 := fun x =>
    (degree_qubitGraph_le (historyMatrix_row_card hrow) (historyMatrix_col_card hcol) x).trans hwc
  have hmain := measure_decodingFailure_le (W := W.comap total) hk hdeg
    (fun x hx hxW => (hd _ (mulVec_total_eq_zero hx) hxW).trans (card_binSupp_total_le x))
    hD' hloc hp hh
  have hcard : Fintype.card (Loc ι ρ T) = Fintype.card ι * (T + 1) + Fintype.card ρ * T := by
    simp [mul_comm]
  rw [hcard] at hmain
  refine le_trans (le_of_eq ?_) hmain
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Submodule.mem_comap, map_add, hDD']

namespace CSSCode

variable [Fintype ρ'] [DecidableEq ρ']

/-- The outcome is wrong: the `X` or the `Z` part of the total error, after the
correction computed from the record, is a nontrivial logical operator. -/
def RepeatedFailure (Q : CSSCode ρ ρ' ι)
    (DX : (Fin (T + 1) → ρ' → ZMod 2) → Loc ι ρ' T → ZMod 2)
    (DZ : (Fin (T + 1) → ρ → ZMod 2) → Loc ι ρ T → ZMod 2)
    (hX : Loc ι ρ' T → ZMod 2) (hZ : Loc ι ρ T → ZMod 2) : Prop :=
  total hX + total (DX (record Q.HZ hX)) ∉ rowSpace Q.HX ∨
    total hZ + total (DZ (record Q.HX hZ)) ∉ rowSpace Q.HZ

/-- **Threshold for CSS codes of bounded degree with repeated faulty
measurement.** Checks have weight at most `w`, qubits lie in at most `c` checks
of each type, and `max c 2 · (w+1) ≤ k + 1`. Qubit errors before each of `T + 1`
rounds and flips in the first `T` rounds are local stochastic noise at rate
`p < p₀ = 1/(2ek)²`; the last round is perfect. Then separate minimum-weight
decoding of the two records fails with probability at most
`((2n(T+1) + (|ρ|+|ρ'|)T) / k) (p/p₀)^(d/2) / (1 - (p/p₀)^(1/2))`. -/
theorem measure_repeated_failure_le (Q : CSSCode ρ ρ' ι) {d w c k : ℕ}
    (hd : Q.DistanceAtLeast d) (hk : 1 ≤ k) (hwc : max c 2 * (w + 1) ≤ k + 1)
    (hrowX : ∀ r, (univ.filter fun i => Q.HX r i ≠ 0).card ≤ w)
    (hcolX : ∀ i, (univ.filter fun r => Q.HX r i ≠ 0).card ≤ c)
    (hrowZ : ∀ r, (univ.filter fun i => Q.HZ r i ≠ 0).card ≤ w)
    (hcolZ : ∀ i, (univ.filter fun r => Q.HZ r i ≠ 0).card ≤ c)
    {DX : (Fin (T + 1) → ρ' → ZMod 2) → Loc ι ρ' T → ZMod 2}
    (hDX : IsMinWeightHistoryDecoder Q.HZ DX)
    {DZ : (Fin (T + 1) → ρ → ZMod 2) → Loc ι ρ T → ZMod 2}
    (hDZ : IsMinWeightHistoryDecoder Q.HX DZ)
    {μ : Measure Ω} {fail : Loc ι (ρ ⊕ ρ') T → Set Ω} {p : ℝ≥0} (hloc : LocalStoch μ fail p)
    (hp : (p : ℝ) < clusterThreshold k)
    {hX : Ω → Loc ι ρ' T → ZMod 2} {hZ : Ω → Loc ι ρ T → ZMod 2}
    (hXq : ∀ ω y, hX ω (.inl y) ≠ 0 → ω ∈ fail (.inl y))
    (hXf : ∀ ω t r, hX ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inr r)))
    (hZq : ∀ ω y, hZ ω (.inl y) ≠ 0 → ω ∈ fail (.inl y))
    (hZf : ∀ ω t r, hZ ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inl r))) :
    μ {ω | Q.RepeatedFailure DX DZ (hX ω) (hZ ω)} ≤
      ENNReal.ofReal ((2 * Fintype.card ι * (T + 1) +
          (Fintype.card ρ + Fintype.card ρ') * T) / k *
        (((p : ℝ) / clusterThreshold k) ^ ((d : ℝ) / 2) / (1 - √(p / clusterThreshold k)))) := by
  classical
  let fX : Loc ι ρ' T → Loc ι (ρ ⊕ ρ') T := Sum.map id (Prod.map id .inr)
  let fZ : Loc ι ρ T → Loc ι (ρ ⊕ ρ') T := Sum.map id (Prod.map id .inl)
  have hfX : Function.Injective fX :=
    Function.injective_id.sumMap (Function.injective_id.prodMap Sum.inr_injective)
  have hfZ : Function.Injective fZ :=
    Function.injective_id.sumMap (Function.injective_id.prodMap Sum.inl_injective)
  have h1 := measure_repeated_decodingFailure_le hk hwc hrowZ hcolZ hd.1 hDX
    (hloc.comp_injective hfX) hp (h := hX) (by
      rintro ω (y | ⟨t, r⟩) hne
      exacts [hXq ω y hne, hXf ω t r hne])
  have h2 := measure_repeated_decodingFailure_le hk hwc hrowX hcolX hd.2 hDZ
    (hloc.comp_injective hfZ) hp (h := hZ) (by
      rintro ω (y | ⟨t, r⟩) hne
      exacts [hZq ω y hne, hZf ω t r hne])
  have hx1 : √((p : ℝ) / clusterThreshold k) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (clusterThreshold_pos hk)]; exact hp
  have hq : 0 ≤ √((p : ℝ) / clusterThreshold k) ^ d / (1 - √((p : ℝ) / clusterThreshold k)) :=
    div_nonneg (by positivity) (by linarith)
  refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hq) (mul_nonneg (by positivity) hq),
    ← sqrt_div_pow_eq_rpow hk]
  congr 1; push_cast; ring

end CSSCode

/-! ### The toric code -/

namespace ToricCode

/-- `p₀ = 1/(18e)²` lies between `4.17 × 10⁻⁴` and `4.18 × 10⁻⁴`. -/
theorem clusterThreshold_nine_bounds :
    4.17e-4 < clusterThreshold 9 ∧ clusterThreshold 9 < 4.18e-4 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have hpos : (0 : ℝ) < (2 * Real.exp 1 * (9 : ℕ)) ^ 2 := by positivity
  rw [clusterThreshold]
  constructor
  · rw [lt_div_iff₀ hpos]; push_cast; nlinarith
  · rw [div_lt_iff₀ hpos]; push_cast; nlinarith

/-- **Toric code with repeated faulty measurement.** `T` faulty rounds and a
perfect one on the `L × L` torus, with local stochastic noise at rate
`p < p₀ = 1/(18e)²` on qubits and measured bits, give a wrong outcome with
probability at most `(2/9) (3T + 2) L² (p/p₀)^(L/2) / (1 - (p/p₀)^(1/2))`. -/
theorem toric_measure_repeated_failure_le (L : ℕ) [NeZero L] {T : ℕ}
    {DX DZ : (Fin (T + 1) → Site L → ZMod 2) → Loc (Edge L) (Site L) T → ZMod 2}
    (hDX : IsMinWeightHistoryDecoder (code L).HZ DX)
    (hDZ : IsMinWeightHistoryDecoder (code L).HX DZ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {fail : Loc (Edge L) (Site L ⊕ Site L) T → Set Ω} {p : ℝ≥0}
    (hloc : LocalStoch μ fail p) (hp : (p : ℝ) < clusterThreshold 9)
    {hX hZ : Ω → Loc (Edge L) (Site L) T → ZMod 2}
    (hXq : ∀ ω y, hX ω (.inl y) ≠ 0 → ω ∈ fail (.inl y))
    (hXf : ∀ ω t r, hX ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inr r)))
    (hZq : ∀ ω y, hZ ω (.inl y) ≠ 0 → ω ∈ fail (.inl y))
    (hZf : ∀ ω t r, hZ ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inl r))) :
    μ {ω | (code L).RepeatedFailure DX DZ (hX ω) (hZ ω)} ≤
      ENNReal.ofReal (2 / 9 * (3 * T + 2) * (L : ℝ) ^ 2 *
        (((p : ℝ) / clusterThreshold 9) ^ ((L : ℝ) / 2) / (1 - √(p / clusterThreshold 9)))) := by
  refine ((code L).measure_repeated_failure_le (d := L) (w := 4) (c := 2) (k := 9)
    (distanceAtLeast L) (by norm_num) (by norm_num)
    starMatrix_row_card starMatrix_col_card faceMatrix_row_card faceMatrix_col_card
    hDX hDZ hloc hp hXq hXf hZq hZf).trans_eq ?_
  have h1 : (Fintype.card (Edge L) : ℝ) = 2 * (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast; ring
  have h2 : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast; ring
  rw [h1, h2]
  congr 1; push_cast; ring

/-- **Exponentially long storage below `p₀`.** Let `p < p₀ = 1/(18e)²` and let
`b ≥ 1` satisfy `b (p/p₀)^(1/2) < 1`. For each `ε > 0` every sufficiently large
torus survives any number `T ≤ b^L` of faulty rounds with failure probability at
most `ε`, for all local stochastic noise at rate `p` and all minimum-weight
decoders. -/
theorem exists_forall_toric_repeated_failure_le {p : ℝ≥0}
    (hp : (p : ℝ) < clusterThreshold 9) {b : ℝ} (hb : 1 ≤ b)
    (hbp : b * √((p : ℝ) / clusterThreshold 9) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ T : ℕ, (T : ℝ) ≤ b ^ L →
      ∀ {DX DZ : (Fin (T + 1) → Site L → ZMod 2) → Loc (Edge L) (Site L) T → ZMod 2},
        IsMinWeightHistoryDecoder (code L).HZ DX → IsMinWeightHistoryDecoder (code L).HX DZ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
        {fail : Loc (Edge L) (Site L ⊕ Site L) T → Set Ω}, LocalStoch μ fail p →
      ∀ {hX hZ : Ω → Loc (Edge L) (Site L) T → ZMod 2},
        (∀ ω y, hX ω (.inl y) ≠ 0 → ω ∈ fail (.inl y)) →
        (∀ ω t r, hX ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inr r))) →
        (∀ ω y, hZ ω (.inl y) ≠ 0 → ω ∈ fail (.inl y)) →
        (∀ ω t r, hZ ω (.inr (t, r)) ≠ 0 → ω ∈ fail (.inr (t, .inl r))) →
        μ {ω | (code L).RepeatedFailure DX DZ (hX ω) (hZ ω)} ≤ ENNReal.ofReal ε := by
  have hp0 : 0 < clusterThreshold 9 := clusterThreshold_pos (by norm_num)
  set x := √((p : ℝ) / clusterThreshold 9) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx1 : x < 1 := by
    rw [hx, Real.sqrt_lt' one_pos, one_pow, div_lt_one hp0]; exact hp
  have hbx0 : 0 ≤ b * x := mul_nonneg (by linarith) hx0
  have hlim : Filter.Tendsto
      (fun L : ℕ => 10 / 9 / (1 - x) * ((L : ℝ) ^ 2 * (b * x) ^ L))
      Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_pow_const_mul_const_pow_of_lt_one 2 hbx0 hbp).const_mul (10 / 9 / (1 - x))
  obtain ⟨L₀, hL₀⟩ := (hlim.eventually_le_const hε).exists_forall_of_atTop
  refine ⟨L₀, fun L _ hL T hT DX DZ hDX hDZ Ω _ μ fail hloc hX hZ h1 h2 h3 h4 =>
    (toric_measure_repeated_failure_le L hDX hDZ hloc hp h1 h2 h3 h4).trans
      (ENNReal.ofReal_le_ofReal (le_trans ?_ (hL₀ L hL)))⟩
  rw [← sqrt_div_pow_eq_rpow (by norm_num), ← hx, mul_pow]
  have h5 : 1 ≤ b ^ L := one_le_pow₀ hb
  have h6 : (3 * (T : ℝ) + 2) ≤ 5 * b ^ L := by linarith
  have h7 : 0 ≤ (L : ℝ) ^ 2 * (x ^ L / (1 - x)) :=
    mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))
  calc 2 / 9 * (3 * (T : ℝ) + 2) * (L : ℝ) ^ 2 * (x ^ L / (1 - x))
      = 2 / 9 * ((3 * (T : ℝ) + 2) * ((L : ℝ) ^ 2 * (x ^ L / (1 - x)))) := by ring
    _ ≤ 2 / 9 * (5 * b ^ L * ((L : ℝ) ^ 2 * (x ^ L / (1 - x)))) := by gcongr
    _ = _ := by ring

end ToricCode

end SKEFTHawking.FaultTolerance
