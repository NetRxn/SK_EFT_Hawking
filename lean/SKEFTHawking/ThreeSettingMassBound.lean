import Mathlib

/-!
# A finite three-setting lower bound on total mass

The settings share one nonnegative mixture. Their responses are its first three moments,
with no normalization imposed on the zeroth moment. For finite exposures the nodes lie
in (0,1]. The inequalities extend to [0,1], but an atom at zero would hide mass in the
degenerate cases. These are constraints on a calibrated model, with no experimental
lifetime correction inferred.
-/

noncomputable section

namespace SKEFTHawking.ThreeSettingMassBound

open Finset

variable {ι : Type*} [Fintype ι] (w z : ι → ℝ)

/-- The response at setting k. At k = 0 this is the total mass. -/
def moment (k : ℕ) : ℝ := ∑ i, w i * z i ^ k

local notation "α" => moment w z 0
local notation "y₁" => moment w z 1
local notation "y₂" => moment w z 2
local notation "y₃" => moment w z 3

/-- Twice the Gram determinant is a sum over ordered pairs, including zero weights. -/
theorem gram_identity :
    2 * (α * y₂ - y₁ ^ 2) = ∑ i, ∑ j, w i * w j * (z i - z j) ^ 2 := by
  rw [show 2 * (α * y₂ - y₁ ^ 2) = α * y₂ + y₂ * α - (y₁ * y₁ + y₁ * y₁) by ring]
  simp only [moment, pow_zero, pow_one, mul_one, sum_mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- The undivided two-setting bound. -/
theorem two_setting (hw : ∀ i, 0 ≤ w i) : y₁ ^ 2 ≤ α * y₂ := by
  have h : 0 ≤ 2 * (α * y₂ - y₁ ^ 2) := by
    rw [gram_identity]
    exact sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)
  linarith

private theorem shift (k : ℕ) :
    moment (fun i ↦ w i * z i) z k = moment w z (k + 1) := by
  simp only [moment, pow_succ', mul_assoc]

private theorem difference (k : ℕ) :
    moment (fun i ↦ w i * (1 - z i)) z k = moment w z k - moment w z (k + 1) := by
  simp only [moment, pow_succ', mul_sub, mul_one, sub_mul, mul_assoc, sum_sub_distrib]

/-- Reweighting by z gives the determinant that controls the gain. -/
theorem shifted_gram (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i) : y₂ ^ 2 ≤ y₁ * y₃ := by
  have h := two_setting (fun i ↦ w i * z i) z (fun i ↦ mul_nonneg (hw i) (hz i))
  simp only [shift] at h
  exact h

/-- Reweighting by 1 − z gives the undivided mass constraint. -/
theorem difference_gram (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, z i ≤ 1) :
    (y₁ - y₂) ^ 2 ≤ (α - y₁) * (y₂ - y₃) := by
  have h := two_setting (fun i ↦ w i * (1 - z i)) z
    (fun i ↦ mul_nonneg (hw i) (sub_nonneg.mpr (hu i)))
  simp only [difference] at h
  exact h

/-- Division is justified only for a positive gap between the last two settings. -/
theorem mass_bound (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, z i ≤ 1) (h : y₃ < y₂) :
    y₁ + (y₁ - y₂) ^ 2 / (y₂ - y₃) ≤ α := by
  have hdiv := (div_le_iff₀ (sub_pos.mpr h)).mpr (difference_gram w z hw hu)
  linarith

/-- Exact gain over the two-setting lower bound. -/
theorem gain (h₂ : 0 < y₂) (h : y₃ < y₂) :
    y₁ + (y₁ - y₂) ^ 2 / (y₂ - y₃) - y₁ ^ 2 / y₂ =
      (y₁ - y₂) * (y₁ * y₃ - y₂ ^ 2) / (y₂ * (y₂ - y₃)) := by
  have hd := sub_pos.mpr h
  field_simp
  ring

private theorem gaps (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i)
    (h : y₃ < y₂) : 0 < y₂ ∧ y₂ < y₁ := by
  have h₃ : 0 ≤ y₃ := sum_nonneg fun i _ ↦ mul_nonneg (hw i) (pow_nonneg (hz i) _)
  have hm : y₂ - y₃ ≤ y₁ - y₂ := by
    simp only [moment, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    linarith only [mul_nonneg (mul_nonneg (hw i) (hz i)) (sq_nonneg (1 - z i))]
  exact ⟨h₃.trans_lt h, by linarith⟩

/-- A third setting can only raise the lower bound. -/
theorem comparison (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i)
    (h : y₃ < y₂) : y₁ ^ 2 / y₂ ≤ y₁ + (y₁ - y₂) ^ 2 / (y₂ - y₃) := by
  obtain ⟨h₂, h₁⟩ := gaps w z hw hz h
  rw [← sub_nonneg, gain w z h₂ h]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr h₁.le)
    (sub_nonneg.mpr (shifted_gram w z hw hz))) (mul_pos h₂ (sub_pos.mpr h)).le

/-- For a positive gap, strict gain is equivalent to a positive shifted determinant. -/
theorem strict_gain_iff (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i)
    (h : y₃ < y₂) :
    y₁ ^ 2 / y₂ < y₁ + (y₁ - y₂) ^ 2 / (y₂ - y₃) ↔ y₂ ^ 2 < y₁ * y₃ := by
  obtain ⟨h₂, h₁⟩ := gaps w z hw hz h
  rw [← sub_pos, gain w z h₂ h, lt_div_iff₀ (mul_pos h₂ (sub_pos.mpr h)), zero_mul,
    mul_pos_iff_of_pos_left (sub_pos.mpr h₁), sub_pos]

/-- A zero denominator forces flat data, including the mass when every node is positive. -/
theorem flat (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 < z i) (hu : ∀ i, z i ≤ 1)
    (h : y₂ = y₃) : α = y₁ ∧ y₁ = y₂ := by
  have h₁ : y₁ = y₂ := by
    have g := difference_gram w z hw hu
    rw [h, sub_self, mul_zero] at g
    rw [h]
    nlinarith [sq_nonneg (y₁ - y₃)]
  refine ⟨?_, h₁⟩
  have hs := difference w z 1
  rw [show 1 + 1 = (2 : ℕ) by rfl, h₁, sub_self] at hs
  simp only [moment, pow_one] at hs
  have he := (sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (hw i) (sub_nonneg.mpr (hu i))) (hz i).le).mp hs
  rw [← sub_eq_zero, ← difference]
  apply sum_eq_zero
  intro i hi
  exact mul_eq_zero_of_left ((mul_eq_zero.mp (he i hi)).resolve_right (hz i).ne') _

/-- With positive nodes a zero shifted determinant also forces the unshifted
determinant to vanish. Thus when y₂ > 0 the mass equals the two-setting bound. -/
theorem rank_one (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 < z i)
    (h : y₂ ^ 2 = y₁ * y₃) : α * y₂ = y₁ ^ 2 := by
  have e := gram_identity (fun i ↦ w i * z i) z
  simp only [shift] at e
  have he : (∑ i, ∑ j, w i * z i * (w j * z j) * (z i - z j) ^ 2) = 0 := by
    rw [← e]
    change 2 * (y₁ * y₃ - y₂ ^ 2) = 0
    rw [h, sub_self, mul_zero]
  have hn (i j : ι) : 0 ≤ w i * z i * (w j * z j) * (z i - z j) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (hw i) (hz i).le)
      (mul_nonneg (hw j) (hz j).le)) (sq_nonneg _)
  have hzsum := (sum_eq_zero_iff_of_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ hn i j).mp he
  suffices ht : 2 * (α * y₂ - y₁ ^ 2) = 0 by linarith
  rw [gram_identity]
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  have hij := (sum_eq_zero_iff_of_nonneg fun j _ ↦ hn i j).mp (hzsum i hi) j hj
  apply (mul_eq_zero.mp (show w i * w j * (z i - z j) ^ 2 * (z i * z j) = 0 by
    linear_combination hij)).resolve_right (mul_pos (hz i) (hz j)).ne'

/-- A two-node realization with strictly positive weights and finite-exposure nodes.
The settings use the same weights, and the zeroth moment records their total. -/
def Realizes (m a b c : ℝ) : Prop :=
  ∃ W Z : Fin 2 → ℝ, (∀ i, 0 < W i) ∧ (∀ i, Z i ∈ Set.Ioc (0 : ℝ) 1) ∧
    moment W Z 0 = m ∧ moment W Z 1 = a ∧ moment W Z 2 = b ∧ moment W Z 3 = c

private theorem pair {u v r s m a b c : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (hm : u + v = m) (ha : u * r + v * s = a) (hb : u * r ^ 2 + v * s ^ 2 = b)
    (hc : u * r ^ 3 + v * s ^ 3 = c) : Realizes m a b c := by
  refine ⟨![u, v], ![r, s], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i <;> assumption
  · simpa [moment, Fin.sum_univ_two] using And.intro hm (And.intro ha (And.intro hb hc))

/-- For strictly ordered positive moments with positive shifted determinant, nodes
(b − c)/(a − b) and 1 attain the bound. If the model requires total mass below one,
the displayed minimum must itself be below one. -/
theorem sharp {a b c : ℝ} (hc : 0 < c) (hbc : c < b) (hab : b < a)
    (hg : b ^ 2 < a * c) : Realizes (a + (a - b) ^ 2 / (b - c)) a b c := by
  let r := (b - c) / (a - b)
  have hr : 0 < r := div_pos (sub_pos.mpr hbc) (sub_pos.mpr hab)
  have ha := (hc.trans hbc).trans hab
  have hra : r * a < b := by
    unfold r
    rw [div_mul_eq_mul_div, div_lt_iff₀ (sub_pos.mpr hab)]
    nlinarith
  have hr1 : r < 1 := (mul_lt_mul_iff_left₀ ha).mp (by simpa using hra.trans hab)
  let q := (a - b) / (1 - r)
  have hq : 0 < q := div_pos (sub_pos.mpr hab) (sub_pos.mpr hr1)
  have hqa : q < a := by
    apply (div_lt_iff₀ (sub_pos.mpr hr1)).mpr
    nlinarith
  let u := q / r
  have hur : u * r = q := div_mul_cancel₀ q hr.ne'
  have hqr : q * (1 - r) = a - b := div_mul_cancel₀ _ (sub_pos.mpr hr1).ne'
  have hrb : r * (a - b) = b - c := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  refine pair (div_pos hq hr) (sub_pos.mpr hqa) ⟨hr, hr1.le⟩
    (s := 1) ⟨zero_lt_one, le_rfl⟩ ?_ ?_ ?_ ?_
  · have hdiff : (a - b) ^ 2 / (b - c) = u - q := by
      rw [div_eq_iff (sub_pos.mpr hbc).ne', ← hrb]
      linear_combination -(a - b) * hqr - (a - b) * hur
    rw [hdiff]
    ring
  · change u * r + (a - q) * 1 = a
    rw [hur]
    ring
  · change u * r ^ 2 + (a - q) * 1 ^ 2 = b
    linear_combination r * hur - hqr
  · change u * r ^ 3 + (a - q) * 1 ^ 3 = c
    linear_combination r ^ 2 * hur - (1 + r) * hqr - hrb

/-- The same three strictly decreasing responses admit two different masses below one.
The first saturates the strengthened bound, while the two-setting minimum is 9/20. -/
theorem distinct_masses :
    Realizes (1/2) (3/10) (1/5) (3/20) ∧ Realizes (23/40) (3/10) (1/5) (3/20) ∧
    (3/10 : ℝ) ^ 2 / (1/5) = 9/20 ∧ (9/20 : ℝ) < 1/2 ∧ (1/2 : ℝ) < 23/40 ∧
    (23/40 : ℝ) < 1 := by
  have h := sharp (a := 3/10) (b := 1/5) (c := 3/20) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at h
  refine ⟨h, ?_, by norm_num⟩
  apply pair (u := 16/55) (v := 25/88) (r := 1/4) (s := 4/5) <;> norm_num [Set.mem_Ioc]

end SKEFTHawking.ThreeSettingMassBound
