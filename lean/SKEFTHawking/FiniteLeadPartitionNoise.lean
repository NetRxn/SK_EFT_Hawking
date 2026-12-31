import SKEFTHawking.FiniteLeadTransport
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Partition noise at fixed transmission

For a finite channel spectrum in the unit interval, the fractional part of the total
transmission determines the least partition sum. Equal channels maximize it. The application
uses the transmitted Gram spectrum at a single nonsingular energy with zero absorption.
The lower bound need not hold for averages over energies.
-/

noncomputable section

namespace SKEFTHawking.NEGF

open Finset Matrix

variable {ι : Type*}

/-- Dimensionless partition sum for a finite family of transmission probabilities. -/
def partitionNoise [Fintype ι] (T : ι → ℝ) : ℝ := ∑ i, T i * (1 - T i)

/-- Periodic continuation of the single-channel partition contribution. -/
def partitionFloor (x : ℝ) : ℝ := Int.fract x * (1 - Int.fract x)

private theorem floor_on_channel {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    partitionFloor x = x * (1 - x) := by
  rcases hx.2.eq_or_lt with h | h
  · simp [h, partitionFloor]
  · simp only [partitionFloor, Int.fract_eq_self.mpr ⟨hx.1, h⟩]

/-- The carry at one changes the gap from twice the product of fractional parts
to twice the product of their complements. -/
theorem partitionFloor_gap (x y : ℝ) :
    partitionFloor x + partitionFloor y - partitionFloor (x + y) =
      if Int.fract x + Int.fract y < 1 then 2 * Int.fract x * Int.fract y
      else 2 * (1 - Int.fract x) * (1 - Int.fract y) := by
  unfold partitionFloor
  split_ifs with h
  · rw [Int.fract_add_eq_add_iff.mpr h]
    ring
  · rw [Int.fract_add_eq_add_sub_one_iff.mpr (le_of_not_gt h)]
    ring

theorem partitionFloor_subadd (x y : ℝ) :
    partitionFloor (x + y) ≤ partitionFloor x + partitionFloor y := by
  rw [← sub_nonneg, partitionFloor_gap]
  split
  · exact mul_nonneg (mul_nonneg zero_le_two (Int.fract_nonneg x)) (Int.fract_nonneg y)
  · exact (mul_pos (mul_pos zero_lt_two (sub_pos.mpr (Int.fract_lt_one x)))
      (sub_pos.mpr (Int.fract_lt_one y))).le

private theorem floor_strict {x y : ℝ} (hx : 0 < Int.fract x) (hy : 0 < Int.fract y) :
    partitionFloor (x + y) < partitionFloor x + partitionFloor y := by
  rw [← sub_pos, partitionFloor_gap]
  split
  · exact mul_pos (mul_pos zero_lt_two hx) hy
  · exact mul_pos (mul_pos zero_lt_two (sub_pos.mpr (Int.fract_lt_one x)))
      (sub_pos.mpr (Int.fract_lt_one y))

private theorem lower_sum (T : ι → ℝ) (h : ∀ i, T i ∈ Set.Icc (0 : ℝ) 1) (s : Finset ι) :
    partitionFloor (∑ i ∈ s, T i) ≤ ∑ i ∈ s, T i * (1 - T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [partitionFloor]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (partitionFloor_subadd _ _).trans (add_le_add (floor_on_channel (h i)).le ih)

private theorem channel_zero_iff {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) 1) :
    x * (1 - x) = 0 ↔ x ∉ Set.Ioo (0 : ℝ) 1 := by
  rw [mul_eq_zero, sub_eq_zero, Set.mem_Ioo]
  rcases h with ⟨h₀, h₁⟩
  constructor
  · rintro (rfl | h) ⟨ha, hb⟩ <;> linarith
  · intro hn
    by_cases hz : x = 0
    · exact Or.inl hz
    · exact Or.inr (le_antisymm (le_of_not_gt fun hx ↦ hn ⟨lt_of_le_of_ne h₀ (Ne.symm hz), hx⟩)
        h₁)

private theorem floor_zero_of_sum_zero (T : ι → ℝ) (h : ∀ i, T i ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset ι) (hz : ∑ i ∈ s, T i * (1 - T i) = 0) :
    Int.fract (∑ i ∈ s, T i) = 0 := by
  have hu := (lower_sum T h s).trans_eq hz
  exact ((Int.fract_nonneg _).eq_or_lt.resolve_right fun hp ↦
    (mul_pos hp (sub_pos.mpr (Int.fract_lt_one _))).not_ge hu).symm

variable [Fintype ι] (T : ι → ℝ)

/-- The lower bound also applies to an empty family. -/
theorem partitionNoise_lower (h : ∀ i, T i ∈ Set.Icc (0 : ℝ) 1) :
    partitionFloor (∑ i, T i) ≤ partitionNoise T :=
  lower_sum T h univ

/-- Equality holds precisely when at most one channel lies strictly between zero and one. -/
theorem partitionNoise_lower_eq_iff (h : ∀ i, T i ∈ Set.Icc (0 : ℝ) 1) :
    partitionNoise T = partitionFloor (∑ i, T i) ↔
      {i | T i ∈ Set.Ioo (0 : ℝ) 1}.Subsingleton := by
  classical
  have hz (s : Finset ι) : (∑ j ∈ s, T j * (1 - T j)) = 0 ↔
      ∀ j ∈ s, T j ∉ Set.Ioo (0 : ℝ) 1 := by
    rw [sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (h j).1 (sub_nonneg.mpr (h j).2))]
    exact forall_congr' fun j ↦ forall_congr' fun _ ↦ channel_zero_iff (h j)
  by_cases he : ∃ i, T i ∈ Set.Ioo (0 : ℝ) 1
  · obtain ⟨i, hi⟩ := he
    let s := univ.erase i
    have hsingle : {j | T j ∈ Set.Ioo (0 : ℝ) 1}.Subsingleton ↔
        ∑ j ∈ s, T j * (1 - T j) = 0 := by
      rw [hz]
      constructor
      · exact fun hs j hj hj' ↦ (mem_erase.mp hj).1 (hs hj' hi)
      · intro hs j hj k hk
        have unique (a : ι) (ha : T a ∈ Set.Ioo (0 : ℝ) 1) : a = i := by
          by_contra hn
          exact hs a (mem_erase.mpr ⟨hn, mem_univ _⟩) ha
        exact (unique j hj).trans (unique k hk).symm
    rw [hsingle, partitionNoise, ← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase univ T (mem_univ i), ← floor_on_channel (h i)]
    have collapse (hr : Int.fract (∑ j ∈ s, T j) = 0) :
        partitionFloor (T i + ∑ j ∈ s, T j) = partitionFloor (T i) := by
      simp only [partitionFloor, ← Int.fract_add_fract (T i) (∑ j ∈ s, T j), hr, add_zero]
    constructor
    · intro heq
      rcases (Int.fract_nonneg (∑ j ∈ s, T j)).eq_or_lt with hr | hr
      · rw [collapse hr.symm] at heq
        exact add_left_cancel (heq.trans (add_zero _).symm)
      · have hp : 0 < Int.fract (T i) := by
          rw [Int.fract_eq_self.mpr ⟨hi.1.le, hi.2⟩]
          exact hi.1
        exact False.elim (((floor_strict hp hr).trans_le
          (add_le_add (le_refl _) (lower_sum T h s))).ne heq.symm)
    · intro hr
      exact (congrArg (partitionFloor (T i) + ·) hr).trans
        ((add_zero _).trans (collapse (floor_zero_of_sum_zero T h s hr)).symm)
  · have hzero := (hz univ).mpr fun j _ hj ↦ he ⟨j, hj⟩
    exact iff_of_true (by rw [partitionNoise, hzero, partitionFloor,
      floor_zero_of_sum_zero T h _ hzero, zero_mul]) (fun j hj ↦ (he ⟨j, hj⟩).elim)

/-- The shortfall from the equal-channel value is exactly the sum of squared deviations.
This identity needs no interval assumption. -/
theorem partitionNoise_residual (hn : 0 < Fintype.card ι) :
    let g := ∑ i, T i
    let μ := g / (Fintype.card ι : ℝ)
    g * (1 - μ) - partitionNoise T = ∑ i, (T i - μ) ^ 2 := by
  intro g μ
  have hn' : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hμ : (Fintype.card ι : ℝ) * μ = g := mul_div_cancel₀ g hn'
  have expand (i : ι) :
      (T i - μ) ^ 2 = T i * (1 - 2 * μ) - T i * (1 - T i) + μ ^ 2 := by ring
  simp only [expand, sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, card_univ,
    nsmul_eq_mul]
  change g * (1 - μ) - partitionNoise T =
    g * (1 - 2 * μ) - partitionNoise T + Fintype.card ι * μ ^ 2
  rw [sq, ← mul_assoc, hμ]
  ring

/-- Sharp bounds for a nonempty finite channel spectrum. -/
theorem partitionNoise_bounds (hn : 0 < Fintype.card ι) (h : ∀ i, T i ∈ Set.Icc (0 : ℝ) 1) :
    let g := ∑ i, T i
    Int.fract g * (1 - Int.fract g) ≤ partitionNoise T ∧
      partitionNoise T ≤ g * (1 - g / Fintype.card ι) := by
  refine ⟨partitionNoise_lower T h, sub_nonneg.mp ?_⟩
  rw [partitionNoise_residual T hn]
  exact sum_nonneg fun i _ ↦ sq_nonneg _

/-- The upper bound is attained exactly by equal channels. -/
theorem partitionNoise_upper_eq_iff (hn : 0 < Fintype.card ι) :
    let g := ∑ i, T i
    partitionNoise T = g * (1 - g / Fintype.card ι) ↔ ∀ i, T i = g / Fintype.card ι := by
  intro g
  rw [eq_comm, ← sub_eq_zero, partitionNoise_residual T hn,
    sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  simp [sub_eq_zero, g]

/-- With no incoming channels there is neither transmission nor partition noise. -/
theorem partitionNoise_empty [IsEmpty ι] : (∑ i, T i) = 0 ∧ partitionNoise T = 0 := by
  simp [partitionNoise]

/-- At either extreme of total transmission the partition sum vanishes. -/
theorem partitionNoise_endpoints (hn : 0 < Fintype.card ι) (h : ∀ i, T i ∈ Set.Icc (0 : ℝ) 1)
    (he : (∑ i, T i) = 0 ∨ (∑ i, T i) = (Fintype.card ι : ℝ)) :
    partitionNoise T = 0 := by
  have hb := partitionNoise_bounds T hn h
  have hn' : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  apply le_antisymm
  · exact hb.2.trans (by rcases he with he | he <;> simp [he, hn'])
  · exact (mul_nonneg (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)).trans hb.1

/-- Every admissible total is attained at the lower bound in the abstract channel box.
Open channels one at a time, leaving at most one partially open. -/
theorem partitionNoise_lower_attained (n : ℕ) (g : ℝ) (hg : g ∈ Set.Icc (0 : ℝ) n) :
    ∃ U : Fin n → ℝ, (∀ i, U i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ i, U i) = g ∧ partitionNoise U = partitionFloor g := by
  induction n generalizing g with
  | zero =>
    have h : g = 0 := le_antisymm (by simpa using hg.2) hg.1
    exact ⟨fun _ ↦ 0, by simp [h, partitionNoise, partitionFloor]⟩
  | succ n ih =>
    rcases le_total g 1 with h | h
    · refine ⟨Fin.cons g (fun _ : Fin n ↦ (0 : ℝ)), ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa only [Fin.cons_zero] using (show g ∈ Set.Icc (0 : ℝ) 1 from ⟨hg.1, h⟩)
        · simp
      · simp [Fin.sum_univ_succ]
      · rw [floor_on_channel (show g ∈ Set.Icc (0 : ℝ) 1 from ⟨hg.1, h⟩)]
        simp [partitionNoise, Fin.sum_univ_succ]
    · have hu := hg.2
      rw [Nat.cast_succ] at hu
      obtain ⟨U, hU, hs, hp⟩ := ih (g - 1) ⟨sub_nonneg.mpr h, by linarith⟩
      refine ⟨Fin.cons (1 : ℝ) U, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp
        · simpa only [Fin.cons_succ] using hU j
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hs]
        ring
      · unfold partitionNoise at hp ⊢
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, sub_self, mul_zero, zero_add, hp,
          partitionFloor, Int.fract_sub_one]

/-- Equal transmission realizes the upper bound for every admissible total. -/
theorem partitionNoise_upper_attained {n : ℕ} (hn : 0 < n) (g : ℝ)
    (hg : g ∈ Set.Icc (0 : ℝ) n) :
    ∃ U : Fin n → ℝ, (∀ i, U i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ i, U i) = g ∧ partitionNoise U = g * (1 - g / n) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun _ ↦ g / n, fun _ ↦ ⟨div_nonneg hg.1 h.le, (div_le_one h).mpr hg.2⟩, ?_, ?_⟩
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ g h.ne']
  · simp only [partitionNoise, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_div_cancel₀ g h.ne']

/-- At one nonsingular energy of a lossless finite device, the Caroli transmission
bounds the partition sum of the right-to-left transmission eigenchannels. -/
theorem finiteLead_partitionNoise_bounds {D L : Type*} [Fintype D] [DecidableEq D]
    [Fintype L] [DecidableEq L] {n : ℕ} (hn : 0 < n) (H : Matrix D D ℂ) (hH : H.IsHermitian)
    (WL : Matrix D L ℂ) (WR : Matrix D (Fin n) ℂ) (E : ℝ)
    (hinv : IsUnit (leadRetardedArg H (fromCols WL WR) E 0).det) :
    let W := fromCols WL WR
    let S := leadScattering H W E 0
    let T := (isHermitian_conjTranspose_mul_self S.toBlocks₁₂).eigenvalues
    let g := transmissionReal (WL * WLᴴ) (WR * WRᴴ) (leadRetardedGreen H W E 0)
    Int.fract g * (1 - Int.fract g) ≤ partitionNoise T ∧
      partitionNoise T ≤ g * (1 - g / n) := by
  intro W S T g
  have hS := Matrix.mem_unitaryGroup_iff'.mp (leadScattering_unitary H hH W E hinv)
  have ht : ∀ i, T i ∈ Set.Icc (0 : ℝ) 1 := rightLead_transmission_eigenvalue_mem_Icc S hS
  have hg : ∑ i, T i = g := by
    simpa only [channelConductance, one_mul] using
      finiteLead_channelConductance_eq_transmission H WL WR E 0 1
  simpa only [Fintype.card_fin, hg] using
    partitionNoise_bounds T (by simpa only [Fintype.card_fin] using hn) ht

end SKEFTHawking.NEGF
