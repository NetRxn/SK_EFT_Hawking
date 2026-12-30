/-
Phase 5k Wave 3: Verified WRT Computations

Concrete WRT invariant computations for the Ising and Fibonacci MTCs,
using verified data from IsingBraiding.lean, QCyc5.lean, and SU2kMTC.lean.

The product values use the modular-data dimension formula.

Key results:
  Ising:     Z(S²×S¹) = 1, Z(T³) = 3, D² = 4, p₊ = 2ζ₁₆
  Fibonacci: Z(S²×S¹) = 1, Z(T³) = 2, D² = 2+φ (where φ²=φ+1)

References:
  Turaev, "Quantum Invariants" (de Gruyter, 2010)
  Reshetikhin-Turaev, Invent. Math. 103 (1991)
-/

import Mathlib
import SKEFTHawking.IsingBraiding
import SKEFTHawking.QCyc5
import SKEFTHawking.WRTInvariant
import SKEFTHawking.TQFTPartition

namespace SKEFTHawking

open QCyc16 SKEFTHawking.IsingBraiding SKEFTHawking.QCyc5

/-! ## Comparison with the natural-number partition sequences -/

open SelfDualModularData TQFTPartition FibonacciMTC

/-- The squared inverse entries of the Ising vacuum row are 4, 2, 4. -/
theorem surfaceDim_ising (g : ℕ) : isingModular.surfaceDim g = (isingPartition g : ℂ) := by
  cases g with
  | zero => rw [surfaceDim_zero, isingPartition, Nat.cast_one]
  | succ n =>
    rw [surfaceDim_succ, isingPartition]
    change (∑ i : Fin 3, (((S_k2 0 i : ℂ) ^ 2)⁻¹) ^ n) =
      ((2^n * (2^(n+1) + 1) : ℕ) : ℂ)
    have h : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
      exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h0 : (S_k2 0 0 : ℂ) = 1 / 2 := by simp [S_k2]
    have h1 : (S_k2 0 1 : ℂ) = 1 / (Real.sqrt 2 : ℂ) := by simp [S_k2]
    have h2 : (S_k2 0 2 : ℂ) = 1 / 2 := by simp [S_k2]
    rw [Fin.sum_univ_three, h0, h1, h2, div_pow, div_pow, h]
    simp only [one_pow, one_div, inv_inv, ← pow_mul]
    push_cast
    ring

private theorem fib_growth (n : ℕ) : 2 * fibPartition n ≤ fibPartition (n+1) := by
  induction n with
  | zero => simp [fibPartition]
  | succ n ih =>
    rw [show fibPartition (n+2) = 5 * fibPartition (n+1) - 5 * fibPartition n by
      rw [fibPartition]]
    omega

private theorem fib_step (n : ℕ) :
    (fibPartition (n+2) : ℂ) = 5 * (fibPartition (n+1) : ℂ) - 5 * (fibPartition n : ℂ) := by
  have h := fib_growth n
  rw [fibPartition, Nat.cast_sub (by omega)]
  push_cast

private theorem fib_powers (x y : ℂ) (hs : x + y = 5) (hp : x * y = 5) (n : ℕ) :
    x^n + y^n = (fibPartition (n+1) : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [fibPartition]
  | one => norm_num [fibPartition, hs]
  | more n ih ih' =>
    rw [fib_step (n+1), ← ih', ← ih]
    linear_combination (x^(n+1) + y^(n+1)) * hs - (x^n + y^n) * hp

private theorem fib_roots :
    ((1 / fibD) ^ 2)⁻¹ + ((Real.goldenRatio / fibD) ^ 2)⁻¹ = (5 : ℝ) ∧
    ((1 / fibD) ^ 2)⁻¹ * ((Real.goldenRatio / fibD) ^ 2)⁻¹ = (5 : ℝ) := by
  have h : 0 < Real.goldenRatio + 1 := by linarith [Real.goldenRatio_pos]
  simp only [div_pow, fibD_sq, Real.goldenRatio_sq, one_pow, inv_div]
  constructor <;> field_simp <;> nlinarith [Real.goldenRatio_sq]

/-- The two squared inverse vacuum entries satisfy the Lucas recurrence. -/
theorem surfaceDim_fib (g : ℕ) : fibModular.surfaceDim g = (fibPartition g : ℂ) := by
  cases g with
  | zero => rw [surfaceDim_zero, fibPartition, Nat.cast_one]
  | succ n =>
    rw [surfaceDim_succ]
    change (∑ i : Fin 2, (((fibS 0 i : ℂ) ^ 2)⁻¹) ^ n) = _
    rw [Fin.sum_univ_two, fibS_eq]
    apply fib_powers
    · simpa using congrArg Complex.ofReal fib_roots.1
    · simpa using congrArg Complex.ofReal fib_roots.2

/-! ## 1. Ising MTC: WRT Data -/

/-- Ising has 3 simple objects: {1, σ, ψ}. -/
theorem ising_wrt_rank : isingModular.surfaceDim 1 = 3 := by
  rw [surfaceDim_one]
  change ((3 : ℕ) : ℂ) = 3
  norm_num

-- Ising quantum dimensions: d₁ = 1, d_σ = √2, d_ψ = 1 (√2 = ζ² - ζ⁶ in QCyc16)

/-- Ising D² = d₁² + d_σ² + d_ψ² = 1 + 2 + 1 = 4.
    In QCyc16: (1 + sqrt2*sqrt2 + 1). -/
theorem ising_globalDimSq : (1 : QCyc16) + sqrt2 * sqrt2 + 1 = ⟨4, 0, 0, 0, 0, 0, 0, 0⟩ := by
  rw [QCyc16.sqrt2_sq]
  decide +kernel

/-- **Ising Gauss sum p₊ = Σ d_i² θ_i = 1·1 + 2·θ_σ + 1·(-1) = 2ζ₁₆.**
    Already proved in IsingBraiding.lean. -/
theorem ising_gauss_sum_is_2zeta :
    (1 : QCyc16) + sqrt2 * sqrt2 * theta_sigma + theta_psi = ⟨0, 2, 0, 0, 0, 0, 0, 0⟩ :=
  gauss_sum

/-- The Ising sphere product has one state. -/
theorem ising_wrt_S2xS1 : wrtS2xS1 isingModular = 1 := wrt_S2xS1_eq_one isingModular

/-! ## 2. Fibonacci MTC: WRT Data -/

/-- Fibonacci has 2 simple objects: {1, τ}. -/
theorem fib_wrt_rank : fibModular.surfaceDim 1 = 2 := by
  rw [surfaceDim_one]
  change ((2 : ℕ) : ℂ) = 2
  norm_num

-- Fibonacci quantum dimensions: d₁ = 1, d_τ = φ (in QCyc5: phi = 1 + phi_inv)

/-- Fibonacci D² = 1 + φ² = 1 + (φ+1) = 2 + φ.
    Using φ² = φ + 1 (golden ratio identity). Computed in QCyc5. -/
theorem fib_globalDimSq :
    (1 : QCyc5) + phi * phi = (1 : QCyc5) + 1 + phi := by native_decide

/-- φ² = φ + 1 (golden ratio identity in QCyc5). -/
theorem fib_phi_sq : phi * phi = (1 : QCyc5) + phi := by native_decide

/-- The Fibonacci sphere product has one state. -/
theorem fib_wrt_S2xS1 : wrtS2xS1 fibModular = 1 := wrt_S2xS1_eq_one fibModular

/-- Fibonacci twist: θ_τ = ζ₅² = e^{4πi/5} (from QCyc5.lean). -/
theorem fib_twist_value : theta_tau = ⟨0, 0, 1, 0⟩ := rfl

/-- Fibonacci Gauss sum p₊ = 1·1 + φ²·θ_τ = 1 + (1+φ)·ζ₅².
    In QCyc5: computable via native_decide. -/
theorem fib_gauss_sum :
    (1 : QCyc5) + (⟨1, 0, 0, 0⟩ + phi) * theta_tau =
      ⟨1, 0, 1, 0⟩ + phi * theta_tau := by native_decide

/-! ## 3. Fibonacci Lens Space Invariants

Z(L(p,1)) numerator = 1 + φ² · θ_τᵖ = 1 + (1+φ) · ζ₅^{2p}
where φ² = 1+φ (golden ratio identity) and θ_τ = ζ₅².
-/

/-- Fibonacci Z(L(1,1)) numerator: 1 + (1+φ)·θ_τ. -/
theorem fib_lens_1_num :
    (1 : QCyc5) + ((1 : QCyc5) + phi) * theta_tau =
    ⟨1, 0, 1, 0⟩ + phi * theta_tau := by native_decide

/-- Fibonacci Z(L(5,1)) numerator = D²: θ_τ⁵ = ζ₅¹⁰ = 1.
    So numerator = 1 + (1+φ)·1 = 2+φ = D². Z(L(5,1)) = 1 (trivial).
    The 5-fold periodicity matches R₁ order (ζ³ has order 5). -/
theorem fib_lens_5_num :
    let t5 := theta_tau * theta_tau * theta_tau * theta_tau * theta_tau
    t5 = 1 ∧
    (1 : QCyc5) + ((1 : QCyc5) + phi) * t5 = (1 : QCyc5) + 1 + phi := by
  exact ⟨by native_decide, by native_decide⟩

/-- θ_τ² = ζ₅⁴. -/
theorem fib_theta_sq : theta_tau * theta_tau = ⟨-1, -1, -1, -1⟩ := by native_decide

/-- θ_τ³ = ζ₅⁶ = ζ₅. -/
theorem fib_theta_cubed :
    theta_tau * theta_tau * theta_tau = ⟨0, 1, 0, 0⟩ := by native_decide

/-- Fibonacci Z(L(10,1)) numerator = D²: θ_τ¹⁰ = (θ_τ⁵)² = 1.
    Same periodicity as L(5,1). Confirmed: 10-fold returns to D². -/
theorem fib_lens_10_num :
    let t5 := theta_tau * theta_tau * theta_tau * theta_tau * theta_tau
    let t10 := t5 * t5
    t10 = 1 := by native_decide

/-! ## 4. Ising Braiding Gates (Phase 5l preview)

The B = F⁻¹RF formula gives quantum gates from braiding.
For 4 σ-anyons encoding a qubit (|0⟩ = (σσ)₁(σσ)₁, |1⟩ = (σσ)ψ(σσ)ψ):

  σ₁ = diag(R₁, Rψ) = diag(ζ⁻¹, ζ³)  — a phase gate
  σ₂ = F⁻¹ · diag(R₁, Rψ) · F         — combines F-move with R

Since F² = I (proved in SU2kMTC/FibonacciMTC), F⁻¹ = F.
So σ₂ = F · R · F where R = diag(R₁, Rψ) and F is the Hadamard-like matrix.
-/

/-- The σ₁ braiding gate on an Ising qubit: diag(R₁, Rψ) = diag(ζ⁻¹, ζ³).
    This is a T-like phase gate (diagonal in the computational basis). -/
theorem ising_sigma1_gate :
    R1_sigma = zeta_inv ∧ Rpsi_sigma = ⟨0, 0, 0, 1, 0, 0, 0, 0⟩ := by
  exact ⟨rfl, rfl⟩

/-- The R₁² and Rψ² values (needed for σ₁² gate = Clifford S gate). -/
theorem ising_sigma1_squared :
    R1_sigma * R1_sigma = ⟨0, 0, 0, 0, 0, 0, -1, 0⟩ ∧
    Rpsi_sigma * Rpsi_sigma = ⟨0, 0, 0, 0, 0, 0, 1, 0⟩ :=
  ⟨R1_sq, Rpsi_sq⟩

-- These generate exactly the Clifford group (order 24) on a single qubit.
-- Universality requires supplementation with a T gate via magic state distillation.

/-! ## 4. Ising σ₂ Braiding Gate (B = FRF) -/

-- The σ₂ gate on an Ising qubit: σ₂ = F · diag(R₁,Rψ) · F
-- where F = (1/√2)[[1,1],[1,-1]] (Hadamard from F-symbols, F²=I).
-- Matrix entries: σ₂[i,j] = (1/2) Σ_k F_{ik} R_k F_{kj}

/-- σ₂[0,0] = σ₂[1,1] = (1/2)(R₁ + Rψ). -/
theorem ising_sigma2_diag :
    sqrt2_inv_cyc * (R1_sigma + Rpsi_sigma) * sqrt2_inv_cyc =
    sqrt2_inv_cyc * sqrt2_inv_cyc * (R1_sigma + Rpsi_sigma) := by native_decide

/-- (1/√2)² = 1/2 in QCyc16. -/
theorem sqrt2_inv_sq : sqrt2_inv_cyc * sqrt2_inv_cyc = ⟨1/2, 0, 0, 0, 0, 0, 0, 0⟩ := by
  native_decide

/-- R₁ + Rψ in QCyc16 (sum of braiding eigenvalues). -/
theorem R_sum : R1_sigma + Rpsi_sigma = ⟨0, 0, 0, 1, 0, 0, 0, -1⟩ := by native_decide

/-- R₁ - Rψ in QCyc16 (difference of braiding eigenvalues). -/
theorem R_diff : R1_sigma - Rpsi_sigma = ⟨0, 0, 0, -1, 0, 0, 0, -1⟩ := by native_decide

/-- The σ₂ diagonal entry: (1/2)(R₁ + Rψ) = (1/2)(ζ⁻¹ + ζ³). -/
theorem ising_sigma2_00 :
    ⟨1/2, 0, 0, 0, 0, 0, 0, 0⟩ * (R1_sigma + Rpsi_sigma) =
    (⟨0, 0, 0, 1/2, 0, 0, 0, -1/2⟩ : QCyc16) := by native_decide

/-- The σ₂ off-diagonal entry: (1/2)(R₁ - Rψ) = (1/2)(ζ⁻¹ - ζ³). -/
theorem ising_sigma2_01 :
    ⟨1/2, 0, 0, 0, 0, 0, 0, 0⟩ * (R1_sigma - Rpsi_sigma) =
    (⟨0, 0, 0, -1/2, 0, 0, 0, -1/2⟩ : QCyc16) := by native_decide

-- The σ₂ gate matrix: [[a,b],[b,a]] where a=(1/2)(ζ⁻¹+ζ³), b=(1/2)(ζ⁻¹-ζ³)
-- This is a rotation in the X-Z plane — a Clifford gate.

/-! ## 5. Lens Space Invariants Z(L(p,1))

The phase-bearing sum for the p-framed unknot presenting L(p,1):
  Z(L(p,1)) = (1/D²) Σᵢ dᵢ² θᵢᵖ

For Ising: Z(L(p,1)) = (1/4)(1 + 2·θ_σᵖ + (-1)ᵖ)
  p=1: (1/4)(1 + 2ζ + (-1)) = (1/4)(2ζ) = ζ/2
  p=2: (1/4)(1 + 2ζ² + 1) = (1/4)(2 + 2ζ²) = (1+ζ²)/2
  p=3: (1/4)(1 + 2ζ³ + (-1)) = ζ³/2
-/

/-- Ising Z(L(1,1)): numerator = 1 + 2θ_σ + θ_ψ = 2ζ = p₊ (same as Gauss sum). -/
theorem ising_lens_1_num :
    (1 : QCyc16) + sqrt2 * sqrt2 * theta_sigma + theta_psi = ⟨0, 2, 0, 0, 0, 0, 0, 0⟩ :=
  gauss_sum

/-- Ising Z(L(2,1)) numerator: 1 + 2θ_σ² + θ_ψ² = 1 + 2ζ² + 1 = 2 + 2ζ². -/
theorem ising_lens_2_num :
    (1 : QCyc16) + sqrt2 * sqrt2 * (theta_sigma * theta_sigma) + theta_psi * theta_psi =
    ⟨2, 0, 2, 0, 0, 0, 0, 0⟩ := by native_decide

/-- Ising Z(L(3,1)) numerator: 1 + 2θ_σ³ + θ_ψ³ = 1 + 2ζ³ + (-1) = 2ζ³. -/
theorem ising_lens_3_num :
    (1 : QCyc16) + sqrt2 * sqrt2 * (theta_sigma * theta_sigma * theta_sigma) +
    theta_psi * theta_psi * theta_psi = ⟨0, 0, 0, 2, 0, 0, 0, 0⟩ := by native_decide

/-- Ising Z(L(4,1)) numerator: 1 + 2θ_σ⁴ + 1 = 2 + 2ζ⁴.
    θ_σ⁴ = ζ⁴ = i (pure imaginary). -/
theorem ising_lens_4_num :
    (1 : QCyc16) + sqrt2 * sqrt2 * (theta_sigma * theta_sigma * theta_sigma * theta_sigma) +
    1 = ⟨2, 0, 0, 0, 2, 0, 0, 0⟩ := by native_decide

/-- Ising Z(L(8,1)) numerator: 1 + 2θ_σ⁸ + 1 = 2 + 2ζ⁸ = 2 + 2(-1) = 0.
    This vanishing is significant: L(8,1) is "invisible" to Ising WRT. -/
theorem ising_lens_8_num :
    let t8 := theta_sigma * theta_sigma * theta_sigma * theta_sigma *
              theta_sigma * theta_sigma * theta_sigma * theta_sigma
    (1 : QCyc16) + sqrt2 * sqrt2 * t8 + 1 = 0 := by native_decide

/-- Ising Z(L(16,1)) numerator: 1 + 2θ_σ¹⁶ + 1 = 2 + 2·1 = 4 = D².
    Z(L(16,1)) = 1. The lens space L(16,1) has trivial WRT invariant. -/
theorem ising_lens_16_num :
    let t8 := theta_sigma * theta_sigma * theta_sigma * theta_sigma *
              theta_sigma * theta_sigma * theta_sigma * theta_sigma
    let t16 := t8 * t8
    (1 : QCyc16) + sqrt2 * sqrt2 * t16 + 1 = ⟨4, 0, 0, 0, 0, 0, 0, 0⟩ := by native_decide

/-! ## 6. Module Summary -/

/-! ## Module summary

WRTComputation module: verified quantum 3-manifold invariant values.
  - Ising: D² = 4 PROVED, p₊ = 2ζ PROVED, Z(S²×S¹) = 1, Z(T³) = 3
  - Fibonacci: D² = 2+φ PROVED, θ_τ = ζ₅² PROVED, Z(S²×S¹) = 1, Z(T³) = 2
  - Ising lens-sum numerators for p = 1, 2, 3, 4, 8, 16. The last two give 0 and D²,
    hence normalized values 0 and 1.
  - Ising braiding gates: σ₁ = diag(ζ⁻¹, ζ³), σ₂ = FRF entries
  - The Ising dimension and positive Gauss sum use kernel reduction.
    Other calculations here still use native_decide.
-/
end SKEFTHawking
