import Mathlib

/-!
# Finite positive-noise kernel bounds

At squared noise x > 0 the normalized response F(x) = D(√x)/√x is assumed to be a
nonnegative constant plus a finite nonnegative sum of 1/(t+x), t ≥ 0. Signed linear
inequalities in the samples follow from a polynomial sign on the nonnegative ray
and a separate check of the constant. The same spectrum must fit every node.

These certificates concern the stated finite model only. They give neither a
realization theorem for a physical generator nor extrapolation to zero noise.
-/

noncomputable section

namespace SKEFTHawking.TransportKernelDualCertificate

open Finset

/-- Finite atoms and a separate constant contribution. -/
structure Spectrum (J : Type*) where
  c : ℝ
  t : J → ℝ
  w : J → ℝ
  hc : 0 ≤ c
  ht : ∀ j, 0 ≤ t j
  hw : ∀ j, 0 ≤ w j

variable {J I : Type*} [Fintype J] [Fintype I] [DecidableEq I]

/-- Normalized response. Its physical domain is x > 0. -/
def Spectrum.F (s : Spectrum J) (x : ℝ) : ℝ :=
  s.c + ∑ j, s.w j * (s.t j + x)⁻¹

/-- The signed sum after clearing each denominator, retaining repeated nodes. -/
def numerator (x a : I → ℝ) (t : ℝ) : ℝ :=
  ∑ i, a i * ∏ j ∈ univ.erase i, (t + x j)

omit [DecidableEq I] in
theorem denominator_pos {x : I → ℝ} (hx : ∀ i, 0 < x i) {t : ℝ} (ht : 0 ≤ t) :
    0 < ∏ i, (t + x i) :=
  prod_pos fun i _ ↦ add_pos_of_nonneg_of_pos ht (hx i)

theorem clear_identity {x : I → ℝ} (hx : ∀ i, 0 < x i) (a : I → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ i, a i * (t + x i)⁻¹) * (∏ i, (t + x i)) = numerator x a t := by
  rw [sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  have hn := (add_pos_of_nonneg_of_pos ht (hx i)).ne'
  rw [← mul_prod_erase univ (fun j ↦ t + x j) (mem_univ i), mul_assoc,
    ← mul_assoc (t + x i)⁻¹, inv_mul_cancel₀ hn, one_mul]

/-- Both signs of a target coefficient are allowed. The sum condition accounts
for the constant term, including spectra with no finite atoms. -/
theorem dual (s : Spectrum J) {x a : I → ℝ} (hx : ∀ i, 0 < x i)
    (hc : 0 ≤ ∑ i, a i) (hp : ∀ t, 0 ≤ t → 0 ≤ numerator x a t) :
    0 ≤ ∑ i, a i * s.F (x i) := by
  have h (j : J) : 0 ≤ ∑ i, a i * (s.t j + x i)⁻¹ := by
    apply nonneg_of_mul_nonneg_left _ (denominator_pos hx (s.ht j))
    rw [clear_identity hx a (s.ht j)]
    exact hp _ (s.ht j)
  simp only [Spectrum.F, mul_add, mul_sum, sum_add_distrib]
  rw [← sum_mul, sum_comm (s := univ) (t := univ) (f := fun i j ↦
    a i * (s.w j * (s.t j + x i)⁻¹))]
  refine add_nonneg (mul_nonneg hc s.hc) (sum_nonneg fun j _ ↦ ?_)
  simpa only [mul_sum, mul_left_comm] using mul_nonneg (s.hw j) (h j)

/-- Simultaneous absolute errors transfer without an independence assumption.
Use zero error and the exact unknown value in the target coordinate. -/
theorem dual_with_errors (s : Spectrum J) {x a y ε : I → ℝ} (hx : ∀ i, 0 < x i)
    (hc : 0 ≤ ∑ i, a i) (hp : ∀ t, 0 ≤ t → 0 ≤ numerator x a t)
    (he : ∀ i, |s.F (x i) - y i| ≤ ε i) :
    0 ≤ (∑ i, a i * y i) + ∑ i, |a i| * ε i := by
  refine (dual s hx hc hp).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have h := (le_abs_self (a i * (s.F (x i) - y i))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)))
  linarith

namespace Sample

/-- Target first, then the three observed squared noises. -/
def nodes : Fin 4 → ℝ := ![1/4, 1, 4, 9]

def lower : Fin 4 → ℝ := ![1, -50575/6728, 21952/841, -131769/6728]

def upper : Fin 4 → ℝ := ![-1, 175/18, -448/9, 121/2]

theorem nodes_pos (i) : 0 < nodes i := by fin_cases i <;> norm_num [nodes]

theorem lower_factor (t : ℝ) :
    numerator nodes lower t = 266175/3364 * (t - 4/13)^2 := by
  norm_num [numerator, nodes, lower, ← Finset.filter_ne', Finset.prod_filter,
    Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

theorem upper_factor (t : ℝ) :
    numerator nodes upper t = 175/9 * t * (t - 2)^2 := by
  norm_num [numerator, nodes, upper, ← Finset.filter_ne', Finset.prod_filter,
    Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

/-- Error radius r applies simultaneously to the three observations of F.
The returned interval is for D(1/2) = F(1/4)/2. -/
theorem enclosure (s : Spectrum J) (r : ℝ)
    (h₁ : |s.F 1 - 4/3| ≤ r) (h₄ : |s.F 4 - 5/12| ≤ r)
    (h₉ : |s.F 9 - 20/99| ≤ r) :
    45/29 - 44745/1682 * r ≤ s.F (1/4) / 2 ∧
      s.F (1/4) / 2 ≤ 20/9 + 60 * r := by
  let y : Fin 4 → ℝ := ![s.F (1/4), 4/3, 5/12, 20/99]
  let ε : Fin 4 → ℝ := ![0, r, r, r]
  have he (i : Fin 4) : |s.F (nodes i) - y i| ≤ ε i := by
    fin_cases i
    · simp [nodes, y, ε]
    · exact h₁
    · exact h₄
    · exact h₉
  have lo := dual_with_errors (a := lower) s nodes_pos
    (by norm_num [lower, Fin.sum_univ_succ])
    (by intro t ht; rw [lower_factor]; positivity) he
  have hi := dual_with_errors (a := upper) s nodes_pos
    (by norm_num [upper, Fin.sum_univ_succ])
    (by intro t ht; rw [upper_factor]; positivity) he
  norm_num [lower, upper, y, ε, Fin.sum_univ_succ] at lo hi
  constructor <;> linarith

/-- Both bounds at radius zero are attained within the same finite model class. -/
theorem attained :
    ∃ l u : Spectrum (Fin 2),
      (l.F 1, l.F 4, l.F 9, l.F (1/4) / 2) = (4/3, 5/12, 20/99, 45/29) ∧
      (u.F 1, u.F 4, u.F 9, u.F (1/4) / 2) = (4/3, 5/12, 20/99, 20/9) := by
  refine ⟨⟨2/117, ![4/13, 0], ![2618/1521, 0], by norm_num,
    by intro i; fin_cases i <;> norm_num, by intro i; fin_cases i <;> norm_num⟩,
    ⟨0, ![0, 2], ![1, 1], le_rfl,
    by intro i; fin_cases i <;> norm_num, by intro i; fin_cases i <;> norm_num⟩, ?_⟩
  norm_num [Spectrum.F, Fin.sum_univ_two]

end Sample
end SKEFTHawking.TransportKernelDualCertificate
