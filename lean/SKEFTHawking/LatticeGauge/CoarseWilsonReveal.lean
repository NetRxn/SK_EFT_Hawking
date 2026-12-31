import SKEFTHawking.LatticeGauge.CoarseWilson

/-!
# Adaptive failure bounds for the pinned reveal

A history may include continuous observations. At each step one site or none is chosen
predictably. The residual failure at that site is recorded by the next step. The local
bound is tested against every event in the history, including any initial information
used to control orientation faults. The construction of the coupling and verification of
these local estimates for the physical law remain separate.
-/

open MeasureTheory

namespace SKEFTHawking.LatticeGauge.CoarseWilson

variable {W : Type*} [mW : MeasurableSpace W] {γ : Measure W} [IsProbabilityMeasure γ]
variable {good : Site → Prop} {p : ℝ} {m : ℕ}

/-- Test a one-step estimate on a history event inside the chosen branch. The
choice order can depend on observations. No site may be tried a second time. -/
structure AdaptiveTrials (γ : Measure W) (good : Site → Prop) (m : ℕ) (p : ℝ) where
  history : ℕ → MeasurableSpace W
  grows : Monotone history
  ambient : ∀ k, history k ≤ mW
  chosen : ℕ → Site → Set W
  failed : ℕ → Site → Set W
  predictable : ∀ k < m, ∀ i, MeasurableSet[history k] (chosen k i)
  observed : ∀ k < m, ∀ i, MeasurableSet[history (k + 1)] (failed k i)
  attempted : ∀ k < m, ∀ i, failed k i ⊆ chosen k i
  single : ∀ k < m, ∀ i j, i ≠ j → Disjoint (chosen k i) (chosen k j)
  once : ∀ k l, k < l → l < m → ∀ i, Disjoint (chosen k i) (chosen l i)
  estimate : ∀ k < m, ∀ i, good i → ∀ E, MeasurableSet[history k] E →
    E ⊆ chosen k i → γ.real (E ∩ failed k i) ≤ p * γ.real E

namespace AdaptiveTrials

/-- A failure at any of the remaining steps, including step k. -/
def missFrom (a : AdaptiveTrials γ good m p) (k : ℕ) (i : Site) : Set W :=
  {w | ∃ l, k ≤ l ∧ l < m ∧ w ∈ a.failed l i}

private theorem branch_bound {F : MeasurableSpace W} (le : F ≤ mW)
    {C : Site → Set W} (hc : ∀ i, MeasurableSet[F] (C i))
    (t : Finset Site) {G : Set W} {b : ℝ}
    (hit : ∀ i ∈ t, ∀ E, MeasurableSet[F] E → E ⊆ C i →
      γ.real (E ∩ G) ≤ b * γ.real E)
    (E : Set W) (hE : MeasurableSet[F] E)
    (skip : ∀ U, MeasurableSet[F] U → U ⊆ E → (∀ i ∈ t, Disjoint U (C i)) →
      γ.real (U ∩ G) ≤ b * γ.real U) : γ.real (E ∩ G) ≤ b * γ.real E := by
  induction t using Finset.induction_on generalizing E with
  | empty => exact skip E hE (fun _ h ↦ h) (by simp)
  | @insert i t _ ih =>
    have left := hit i (by simp) (E ∩ C i) (hE.inter (hc i)) Set.inter_subset_right
    have right := ih (fun j hj ↦ hit j (Finset.mem_insert_of_mem hj))
      (E \ C i) (hE.diff (hc i)) (fun U hu hsub hd ↦ by
        apply skip U hu (fun _ hw ↦ (hsub hw).1)
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Set.disjoint_left.mpr fun _ hw ↦ (hsub hw).2
        · exact hd j hj)
    rw [← measureReal_inter_add_sdiff (μ := γ) (s := E ∩ G) (le _ (hc i)),
      ← measureReal_inter_add_sdiff (μ := γ) (s := E) (le _ (hc i)), mul_add]
    rw [show E ∩ G ∩ C i = E ∩ C i ∩ G by ext; simp [and_right_comm],
      show (E ∩ G) \ C i = (E \ C i) ∩ G by ext; simp [and_right_comm]]
    exact add_le_add left right

omit [IsProbabilityMeasure γ] in
private theorem now {a : AdaptiveTrials γ good m p} {k : ℕ} {i : Site} {w : W}
    (hc : w ∈ a.chosen k i) (hm : w ∈ a.missFrom k i) : w ∈ a.failed k i := by
  obtain ⟨l, hl, hlm, hf⟩ := hm
  rcases hl.eq_or_lt with rfl | hlt
  · exact hf
  · exact (Set.disjoint_left.mp (a.once k l hlt hlm i) hc (a.attempted l hlm i hf)).elim

omit [IsProbabilityMeasure γ] in
private theorem later {a : AdaptiveTrials γ good m p} {k : ℕ} {i : Site} {w : W}
    (hc : w ∉ a.chosen k i) (hm : w ∈ a.missFrom k i) : w ∈ a.missFrom (k + 1) i := by
  obtain ⟨l, hl, hlm, hf⟩ := hm
  rcases hl.eq_or_lt with rfl | hlt
  · exact (hc (a.attempted _ hlm i hf)).elim
  · exact ⟨l, hlt, hlm, hf⟩

/-- Bound the probability that all targets in a finite good family fail inside
every history event, without summing over possible adaptive reveal orders. -/
theorem joint (a : AdaptiveTrials γ good m p) (hp : 0 ≤ p)
    {k : ℕ} (hk : k ≤ m) (t : Finset Site) (ht : ∀ i ∈ t, good i)
    (E : Set W) (hE : MeasurableSet[a.history k] E) :
    γ.real (E ∩ ⋂ i ∈ t, a.missFrom k i) ≤ p ^ t.card * γ.real E := by
  induction hk using Nat.decreasingInduction generalizing t E with
  | self =>
    rcases t.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    have he : (E ∩ ⋂ j ∈ t, a.missFrom m j) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨l, hl, hlm, _⟩ := Set.mem_iInter₂.mp hw.2 i hi
      exact hlm.not_ge hl
    rw [he, measureReal_empty]
    exact mul_nonneg (pow_nonneg hp _) measureReal_nonneg
  | of_succ k hk ih =>
    refine branch_bound (a.ambient k) (a.predictable k hk) t ?_ E hE ?_
    · intro i hi U hu hsub
      have hnext := ih (t.erase i) (fun j hj ↦ ht j (Finset.erase_subset _ _ hj))
        (U ∩ a.failed k i) ((a.grows (Nat.le_succ k) _ hu).inter (a.observed k hk i))
      refine (measureReal_mono ?_).trans (hnext.trans ?_)
      · intro w hw
        have hwi := hsub hw.1
        have hall := Set.mem_iInter₂.mp hw.2
        refine ⟨⟨hw.1, now hwi (hall i hi)⟩, Set.mem_iInter₂.mpr ?_⟩
        intro j hj
        obtain ⟨hne, hjt⟩ := Finset.mem_erase.mp hj
        exact later (Set.disjoint_left.mp (a.single k hk i j hne.symm) hwi) (hall j hjt)
      · rw [← Finset.card_erase_add_one hi, pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (a.estimate k hk i (ht i hi) U hu hsub)
          (pow_nonneg hp _)
    · intro U hu _ hd
      refine (measureReal_mono ?_).trans (ih t ht U (a.grows (Nat.le_succ k) _ hu))
      intro w hw
      exact ⟨hw.1, Set.mem_iInter₂.mpr fun i hi ↦
        later (Set.disjoint_left.mp (hd i hi) hw.1) (Set.mem_iInter₂.mp hw.2 i hi)⟩

omit [IsProbabilityMeasure γ] in
/-- The entire failure event is observable by the last history. -/
theorem measurable_missFrom (a : AdaptiveTrials γ good m p) (k : ℕ) (i : Site) :
    MeasurableSet[a.history m] (a.missFrom k i) := by
  have he : a.missFrom k i = ⋃ l : ℕ, ⋃ (_ : k ≤ l), ⋃ (_ : l < m), a.failed l i := by
    ext w
    simp [missFrom, and_left_comm]
  rw [he]
  exact MeasurableSet.iUnion fun l ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun hl ↦ a.grows hl _ (a.observed l hl i)

/-- A sufficient local criterion for the rarity field of `Reveal`. Orientation
faults are known initially. The one-step residual bound must still hold with
this information included in the history. No independence of the two faults
or of residual failures at different sites is required. -/
theorem rare (a : AdaptiveTrials γ good m (1 / 32))
    {marked fault : Site → Set W}
    (cover : ∀ i, good i → marked i ⊆ fault i ∪ a.missFrom 0 i)
    (known : ∀ i, good i → MeasurableSet[a.history 0] (fault i))
    (faults : ∀ u : Finset Site, (∀ i ∈ u, good i) →
      γ.real (⋂ i ∈ u, fault i) ≤ (1 / 32) ^ u.card)
    (t : Finset Site) (ht : ∀ i ∈ t, good i) :
    γ.real (⋂ i ∈ t, marked i) ≤ (1 / 16) ^ t.card := by
  refine rare_of_faults cover ?_ t ht
  intro u v _ huv
  have hu : ∀ i ∈ u, good i := fun i hi ↦ huv i (Finset.mem_union_left _ hi)
  have hv : ∀ i ∈ v, good i := fun i hi ↦ huv i (Finset.mem_union_right _ hi)
  have hE : MeasurableSet[a.history 0] (⋂ i ∈ u, fault i) :=
    MeasurableSet.biInter u.countable_toSet (fun i hi ↦ known i (hu i hi))
  refine (a.joint (by norm_num) (Nat.zero_le _) v hv _ hE).trans ?_
  rw [pow_add, mul_comm]
  exact mul_le_mul_of_nonneg_right (faults u hu) (by positivity)

end AdaptiveTrials
end SKEFTHawking.LatticeGauge.CoarseWilson
