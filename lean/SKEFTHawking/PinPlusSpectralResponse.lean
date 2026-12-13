import SKEFTHawking.AnomalyPhaseCharacter

/-!
# Abel regularization of a signed Dirac spectrum on the RP⁴ model

The spectral input is Metlitski, arXiv:1510.05663, Appendix D, (D16)–(D19).
At level `n` the eigenvalues `±(n + 2)` have respective parities `(-1)^(n+1)` and `(-1)^n`.
Keeping parity `+1` selects the negative lowest eigenvalue and parity `-1` the positive one.
We label these two alternating towers by the sign of the lowest eigenvalue.

We compute the Abel limit in the **unreduced** η normalization of (D18). The reduced value
in (D19) has an extra factor of one half. We use the one-field convention `exp(-π i η / 2)`
(Witten, arXiv:1508.04715, Appendix C, p. 85).

The spectrum is specified here. Deriving it from the geometric Dirac operator, matching
Abel regularization to analytic continuation of the APS η-function, and relating the
phase to a physical field via a Smith map are separate inputs. Agreement with a quantum
phase is equality in ℂ only.
-/

namespace SKEFTHawking.PinPlusSpectralResponse

open Filter
open scoped Topology

noncomputable section

/-- The two sign choices at the bottom of the tower. -/
inductive Lift
  | positive
  | negative

/-- Sign of the eigenvalue of magnitude two. -/
def Lift.firstSign : Lift → ℤ
  | .positive => 1
  | .negative => -1

/-- Level multiplicity in the polynomial form of the spectral input. -/
def multiplicity (n : ℕ) : ℝ := 2 / 3 * (n + 1 : ℝ) * (n + 2 : ℝ) * (n + 3 : ℝ)

/-- Convert the cubic coefficient to the binomial basis for summation. -/
theorem multiplicity_eq_choose (n : ℕ) : multiplicity n = 4 * ((n + 3).choose 3 : ℝ) := by
  have h := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.ascFactorial_eq_factorial_mul_choose n 3)
  norm_num [Nat.ascFactorial, Nat.factorial] at h
  unfold multiplicity
  linear_combination 2 / 3 * h

/-- Signed multiplicity of the level of absolute eigenvalue `n + 2`. -/
def signedMultiplicity (l : Lift) (n : ℕ) : ℝ :=
  (l.firstSign : ℝ) * (-1) ^ n * multiplicity n

/-- Damping uses the absolute eigenvalue, including the spectral shift by two. -/
def radialSum (l : Lift) (r : ℝ) : ℝ :=
  ∑' n : ℕ, signedMultiplicity l n * r ^ (n + 2)

/-- The binomial series at `-r` sums the alternating tower for every real `|r| < 1`. -/
theorem hasSum_signedMultiplicity (l : Lift) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ signedMultiplicity l n * r ^ (n + 2))
      ((l.firstSign : ℝ) * 4 * r ^ 2 / (1 + r) ^ 4) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one 3
    (show ‖-r‖ < 1 by simpa only [norm_neg, Real.norm_eq_abs] using hr)
  rw [sub_neg_eq_add] at h
  convert! (h.mul_left ((l.firstSign : ℝ) * 4 * r ^ 2)) using 1
  · funext n
    unfold signedMultiplicity
    rw [multiplicity_eq_choose, pow_add, neg_pow]
    ring
  · ring

/-- Limit from inside the convergence interval. The series need not be summed at `r = 1`. -/
theorem tendsto_radialSum (l : Lift) :
    Tendsto (radialSum l) (𝓝[<] 1) (𝓝 ((l.firstSign : ℝ) / 4)) := by
  have h : ContinuousAt (fun r : ℝ ↦ (l.firstSign : ℝ) * 4 * r ^ 2 / (1 + r) ^ 4) 1 := by
    fun_prop (disch := norm_num)
  have ht := h.continuousWithinAt (s := Set.Iio 1) |>.tendsto
  have he : (l.firstSign : ℝ) * 4 * (1 : ℝ) ^ 2 / (1 + 1) ^ 4 = (l.firstSign : ℝ) / 4 := by ring
  rw [he] at ht
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with r hr
  exact (hasSum_signedMultiplicity l (abs_lt.mpr hr)).tsum_eq.symm

/-- Abel value defined directly from the signed spectral series. -/
def abelEta (l : Lift) : ℝ := limUnder (𝓝[<] 1) (radialSum l)

/-- The lifts have opposite Abel values, `1/4` and `-1/4`. -/
theorem abelEta_eq (l : Lift) : abelEta l = (l.firstSign : ℝ) / 4 :=
  (tendsto_radialSum l).limUnder_eq

/-- One-field exponential in the minus-sign convention. -/
def oneFieldPhase (l : Lift) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * Complex.I * (abelEta l : ℂ) / 2)

/-- Both lifts give the same nontrivial sign for eight copies. -/
theorem oneFieldPhase_pow_eight (l : Lift) : oneFieldPhase l ^ 8 = -1 := by
  unfold oneFieldPhase
  rw [← Complex.exp_nat_mul, abelEta_eq]
  cases l
  · convert Complex.exp_neg_pi_mul_I using 2
    norm_num [Lift.firstSign]
    ring
  · convert Complex.exp_pi_mul_I using 2
    norm_num [Lift.firstSign]
    ring

/-- The spectral exponential has exact order sixteen in ℂ. -/
theorem oneFieldPhase_order (l : Lift) : orderOf (oneFieldPhase l) = 16 := by
  apply orderOf_eq_prime_pow (p := 2) (n := 3)
  · change oneFieldPhase l ^ 8 ≠ 1
    rw [oneFieldPhase_pow_eight]
    norm_num
  · rw [pow_succ (2 : ℕ) 3, pow_mul]
    rw [show (2 : ℕ) ^ 3 = 8 by decide, oneFieldPhase_pow_eight]
    norm_num

open AnomalyPhase

/-- The character label is determined by the first eigenvalue sign after taking the limit. -/
theorem oneFieldPhase_eq_anomalyPhase (l : Lift) :
    oneFieldPhase l = anomalyPhase (-l.firstSign) := by
  unfold oneFieldPhase anomalyPhase
  rw [abelEta_eq]
  congr 1
  push_cast
  ring

/-- The two lifts are distinguished by the normalized Ising sum despite the same eighth power. -/
theorem oneFieldPhase_eq_isingPhase_iff (l : Lift) :
    oneFieldPhase l = isingPhase ↔ l = .negative := by
  rw [oneFieldPhase_eq_anomalyPhase, anomalyPhase_eq_isingPhase_iff]
  cases l <;> simp [Lift.firstSign]

end

end SKEFTHawking.PinPlusSpectralResponse
