import SKEFTHawking.IsingHopfTrace
import SKEFTHawking.AnomalyPhaseCharacter

/-!
# The Ising Hopf traces as complex numbers

`IsingHopfTrace` compares coordinates in ℚ(√2). Evaluating ζ at exp(iπ/8) sends the
cyclotomic √2 = ζ² − ζ⁶ to the positive real √2, so the comparison is an equality in ℂ.
-/

namespace SKEFTHawking.IsingHopfTrace

open AnomalyPhase

theorem isingRoot_sq :
    isingRoot ^ 2 = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
  have h : isingRoot ^ 2 = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    unfold isingRoot
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

theorem isingRoot_sqrt_two : isingRoot ^ 2 - isingRoot ^ 6 = ((Real.sqrt 2 : ℝ) : ℂ) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [show isingRoot ^ 6 = (isingRoot ^ 2) ^ 3 by ring, isingRoot_sq]
  push_cast
  linear_combination
    (-(((Real.sqrt 2 : ℝ) : ℂ) ^ 3 / 8 * (Complex.I + 3))) * Complex.I_sq -
      (((Real.sqrt 2 : ℝ) : ℂ) * (Complex.I - 1) / 4) * hs

/-- Coordinates (u,v) evaluate to the real number u + v√2. -/
theorem evalIsing_cyclotomicValue (p : ℚ × ℚ) :
    evalIsing (cyclotomicValue p) = ((realValue p : ℝ) : ℂ) := by
  simp only [evalIsing, cyclotomicValue, realValue]
  push_cast
  linear_combination (p.2 : ℂ) * isingRoot_sqrt_two

/-- Every ordered Hopf trace evaluates to twice the modular S-matrix entry in ℂ. -/
theorem evalIsing_hopf_trace (a b : Fin 3) :
    evalIsing (fusionTrace (su2kFusion 2 a b) dimension (braid a b) (braid b a)) =
      ((2 * S_k2 a b : ℝ) : ℂ) := by
  rw [oriented_trace_table, evalIsing_cyclotomicValue, coordinates_match_modular_S]

end SKEFTHawking.IsingHopfTrace
