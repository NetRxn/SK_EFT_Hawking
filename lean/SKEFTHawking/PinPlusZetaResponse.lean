import Mathlib

/-!
# Zeta continuation of the alternating cubic tower

For the sign choice with positive lowest eigenvalue, the unreduced spectral sum has
magnitude parameter `m = n + 2` and signed multiplicity `(-1)^m (2/3) (m³ - m)`.
We prove agreement with a zeta expression in the half-plane of absolute convergence
and evaluate its continuation at zero. The spectrum is input to this calculation.
-/

namespace SKEFTHawking.PinPlusZetaResponse

noncomputable section

/-- Twice the even part minus the full series gives the sign positive on even integers. -/
private theorem hasSum_alternating {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m / (m : ℂ) ^ z)
      ((2 ^ (1 - z) - 1) * riemannZeta z) := by
  have h : HasSum (fun m : ℕ ↦ 1 / (m : ℂ) ^ z) (riemannZeta z) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hz]
    exact (Complex.summable_one_div_nat_cpow.mpr hz).hasSum
  have he : HasSum (fun m : ℕ ↦ ((-1 : ℂ) ^ m + 1) / (m : ℂ) ^ z)
      (2 ^ (1 - z) * riemannZeta z + 0) := by
    apply HasSum.even_add_odd
    · refine (h.mul_left ((2 : ℂ) ^ (1 - z))).congr_fun fun m ↦ ?_
      rw [pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow, Complex.cpow_sub 1 z (by norm_num : (2 : ℂ) ≠ 0),
        Complex.cpow_one, Nat.cast_ofNat, div_mul_div_comm]
      norm_num
    · refine hasSum_zero.congr_fun fun m ↦ ?_
      simp [pow_succ, pow_mul]
  rw [add_zero] at he
  rw [sub_mul, one_mul]
  refine (he.sub h).congr_fun fun m ↦ ?_
  rw [← sub_div, add_sub_cancel_right]

/-- Zeta expression for the unreduced positive-first tower. -/
def zetaEta (s : ℂ) : ℂ :=
  2 / 3 * ((2 ^ (4 - s) - 1) * riemannZeta (s - 3) -
    (2 ^ (2 - s) - 1) * riemannZeta (s - 1))

/-- Both shifted zeta factors are holomorphic off their possible poles. -/
theorem differentiableAt_zetaEta {s : ℂ} (h₂ : s ≠ 2) (h₄ : s ≠ 4) :
    DifferentiableAt ℂ zetaEta s := by
  have h₃ : s - 3 ≠ 1 := fun h ↦ h₄ (by linear_combination h)
  have h₁ : s - 1 ≠ 1 := fun h ↦ h₂ (by linear_combination h)
  have hd₃ : DifferentiableAt ℂ (fun z : ℂ ↦ riemannZeta (z - 3)) s :=
    (differentiableAt_riemannZeta h₃).comp (f := fun z : ℂ ↦ z - 3) s (by fun_prop)
  have hd₁ : DifferentiableAt ℂ (fun z : ℂ ↦ riemannZeta (z - 1)) s :=
    (differentiableAt_riemannZeta h₁).comp (f := fun z : ℂ ↦ z - 1) s (by fun_prop)
  unfold zetaEta
  fun_prop (disch := norm_num)

/-- Bernoulli values at indices four and two determine the continued value. -/
theorem zetaEta_zero : zetaEta 0 = 1 / 4 := by
  have h₃ := riemannZeta_neg_nat_eq_bernoulli 3
  have h₁ := riemannZeta_neg_nat_eq_bernoulli 1
  norm_num [show bernoulli 4 = -1 / 30 by decide +kernel] at h₃ h₁
  norm_num [zetaEta, h₃, h₁, Complex.cpow_ofNat]

/-- Agreement on the convergence half-plane, starting at positive integer magnitude one.
The extra first coefficient vanishes because `1³ - 1 = 0`. -/
theorem hasSum_zetaEta_succ {s : ℂ} (hs : 4 < s.re) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * (2 / 3) *
      ((n + 1 : ℂ) ^ 3 - (n + 1 : ℂ)) / (n + 1 : ℂ) ^ s) (zetaEta s) := by
  have h₃ : 1 < (s - 3).re := by norm_num; linarith
  have h₁ : 1 < (s - 1).re := by norm_num; linarith
  have h := ((hasSum_alternating h₃).sub (hasSum_alternating h₁)).mul_left ((2 : ℂ) / 3)
  have h' := (hasSum_nat_add_iff' 1).mpr h
  rw [show (1 : ℂ) - (s - 3) = 4 - s by ring, show (1 : ℂ) - (s - 1) = 2 - s by ring] at h'
  simp only [Finset.sum_range_one, Nat.cast_zero, Complex.zero_cpow
    (Complex.ne_zero_of_one_lt_re h₃), Complex.zero_cpow (Complex.ne_zero_of_one_lt_re h₁),
    div_zero, sub_zero, mul_zero] at h'
  refine h'.congr_fun fun n ↦ ?_
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Nat.cast_add, Nat.cast_one, Complex.cpow_sub s 3 hn, Complex.cpow_sub s 1 hn,
    Complex.cpow_ofNat, Complex.cpow_one, div_div_eq_mul_div, div_div_eq_mul_div]
  ring

/-- The spectral indexing starts at magnitude two with positive sign. -/
theorem hasSum_zetaEta {s : ℂ} (hs : 4 < s.re) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (2 / 3) *
      ((n + 2 : ℂ) ^ 3 - (n + 2 : ℂ)) / (n + 2 : ℂ) ^ s) (zetaEta s) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_zetaEta_succ hs)
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_pow, sub_self, mul_zero,
    zero_div, sub_zero] at h
  refine h.congr_fun fun n ↦ ?_
  rw [pow_succ, pow_succ, Nat.cast_add, Nat.cast_one, show (n : ℂ) + 1 + 1 = n + 2 by ring]
  ring

/-- An analytic continuation domain containing both the convergence half-plane and zero. -/
theorem analyticOnNhd_zetaEta : AnalyticOnNhd ℂ zetaEta ({2, 4}ᶜ : Set ℂ) := by
  have hfin : ({2, 4} : Set ℂ).Finite := by simp
  refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_) hfin.isClosed.isOpen_compl
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
  exact (differentiableAt_zetaEta hs.1 hs.2).differentiableWithinAt

/-- The series fixes the continuation uniquely on the twice-punctured plane.
The identity theorem applies because removing finitely many points leaves ℂ connected. -/
theorem eqOn_zetaEta {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F ({2, 4}ᶜ : Set ℂ))
    (hsum : ∀ s : ℂ, 4 < s.re → HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (2 / 3) *
      ((n + 2 : ℂ) ^ 3 - (n + 2 : ℂ)) / (n + 2 : ℂ) ^ s) (F s)) :
    Set.EqOn F zetaEta ({2, 4}ᶜ : Set ℂ) := by
  have hfin : ({2, 4} : Set ℂ).Finite := by simp
  have hc := hfin.countable.isConnected_compl_of_one_lt_rank (by simp)
  have h₅ : 5 ∈ ({2, 4}ᶜ : Set ℂ) := by norm_num
  refine hF.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_zetaEta hc.2 h₅ ?_
  refine Filter.eventually_of_mem (U := {s : ℂ | 4 < s.re}) ?_ (fun s hs ↦ ?_)
  · apply (Complex.continuous_re.isOpen_preimage (Set.Ioi 4) isOpen_Ioi).mem_nhds
    change 4 < (5 : ℂ).re
    norm_num
  · exact (hsum s hs).unique (hasSum_zetaEta hs)

end

end SKEFTHawking.PinPlusZetaResponse
