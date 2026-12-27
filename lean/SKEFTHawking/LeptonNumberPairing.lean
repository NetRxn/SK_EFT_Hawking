import SKEFTHawking.ADWEffectivePotential

/-!
# Lepton number and the pairing interaction

The Majorana bilinear `P = ν_Rᵀ C ν_R` lowers lepton number by two: `[N, P] = −2P`
(`charge_of_anticommutators`). For a theory that conserves lepton number this file separates three
statements.

* An explicit Majorana mass `P† + P` is not allowed. It commutes with `N` only if `P = 0`
  (`mass_term_conserved_iff`).
* The pairing interaction `P†P` is allowed. It always commutes with `N` (`pairing_conserved`).
* If the state is also symmetric, the expectation value of `P` is zero (`expectation_eq_zero`). A
  Majorana mass therefore needs a state that breaks the symmetry. A discrete symmetry under which `P`
  changes sign gives the same result (`expectation_eq_zero_of_odd`). The generator of the `ℤ₄` that
  contains fermion parity is such a symmetry. A gapped phase that keeps one of these symmetries therefore
  has no Majorana condensate, and its gap is not a Majorana mass. Both theorems take the symmetry as a
  map on the operators, so they also apply in infinite volume, where the total charge is not one of the
  local operators.

Such states occur in the mean-field model. The one-loop potential with a momentum cutoff is a function
of a complex gap `Δ`. Above the critical coupling its minima form the circle `‖Δ‖ = C₀` with `C₀ > 0`
(`exists_minimum_circle`), and every rotation that changes the phase of the gap sends each minimum to a
different one (`broken_in_mean_field`).

The size of the mass follows from the gap equation. The formula `Λ·exp(−1/(2(G/G_c − 1)))` does not
solve it. It is smaller than the solution at every coupling above the critical one
(`exponential_lt_gap`). Such a form is familiar from pairing at a Fermi surface. This four-dimensional
cutoff model does not have it. Every positive mass solves the gap equation for exactly one coupling
(`gap_iff_coupling`), so the equation predicts a mass only if the coupling is known. A mass at one
percent of the cutoff needs a coupling within 0.11 percent of the critical one
(`coupling_lt_of_mass_le`).

For `L = g P†P` with the mass term `½ΔP + h.c.`, the coupling in the potential is `G = 2g`, and `G > 0`
means attraction. `N` counts the two-component fermions of mass `‖Δ‖`. The potential is not derived
from a four-fermion action here, no Goldstone boson is constructed, and no substrate is shown to have an
attractive pairing coupling.
-/

noncomputable section
open Real SKEFTHawking.ADWEffectivePotential

namespace SKEFTHawking.LeptonNumberPairing

section Operators
variable {A : Type*} [Ring A] [StarRing A] {N P : A}

/-- The adjoint of a bilinear of charge `−2` has charge `+2`. -/
theorem commutator_star (hN : star N = N) (hP : N * P - P * N = -(2 * P)) :
    N * star P - star P * N = 2 * star P := by
  have h := congrArg star hP
  simp only [star_sub, star_mul, star_neg, hN, star_ofNat] at h
  rw [← neg_sub, h, neg_neg, two_mul, mul_two]

/-- **The pairing interaction conserves lepton number.** -/
theorem pairing_conserved (hN : star N = N) (hP : N * P - P * N = -(2 * P)) :
    Commute N (star P * P) := by
  have h := commutator_star hN hP
  rw [commute_iff_eq, ← sub_eq_zero]
  calc N * (star P * P) - star P * P * N
      = (N * star P - star P * N) * P + star P * (N * P - P * N) := by noncomm_ring
    _ = 0 := by rw [h, hP]; noncomm_ring

/-- **An explicit Majorana mass conserves lepton number only if the bilinear vanishes.** -/
theorem mass_term_conserved_iff [IsAddTorsionFree A] (hN : star N = N)
    (hP : N * P - P * N = -(2 * P)) : Commute N (star P + P) ↔ P = 0 := by
  have h := commutator_star hN hP
  refine ⟨fun hc => ?_, fun h0 => by simp [h0]⟩
  have key : ∀ x : A, 2 * x = 0 → x = 0 := fun x hx => by
    rw [two_mul, ← two_nsmul] at hx
    exact (nsmul_eq_zero_iff_right two_ne_zero).1 hx
  -- The commutator with the mass term is `2(P† − P)`. A second one gives `4(P† + P)`.
  have h1 : star P - P = 0 := key _ <| by
    calc 2 * (star P - P) = (N * star P - star P * N) + (N * P - P * N) := by
          rw [h, hP]; noncomm_ring
      _ = N * (star P + P) - (star P + P) * N := by noncomm_ring
      _ = 0 := sub_eq_zero.2 hc
  have h2 : star P = P := sub_eq_zero.1 h1
  rw [h2, hP] at h
  refine key _ (key _ ?_)
  calc 2 * (2 * P) = 2 * P - -(2 * P) := by noncomm_ring
    _ = 0 := by rw [h, sub_self]

omit [StarRing A] in
/-- The pair operator `a b` of two fermion modes has charge `−2`. This follows from the anticommutation
    relations, with `a'` and `b'` the adjoints. -/
theorem charge_of_anticommutators {a b a' b' : A}
    (h1 : a * a' + a' * a = 1) (h2 : b * b' + b' * b = 1)
    (h4 : b * a' + a' * b = 0)
    (h5 : a * b + b * a = 0) (h6 : a * a = 0) (h7 : b * b = 0) :
    (a' * a + b' * b) * (a * b) - (a * b) * (a' * a + b' * b) = -(2 * (a * b)) := by
  have e1 : a * a' = 1 - a' * a := eq_sub_of_add_eq h1
  have e2 : b * b' = 1 - b' * b := eq_sub_of_add_eq h2
  have e4 : b * a' = -(a' * b) := eq_neg_of_add_eq_zero_left h4
  have e5 : b * a = -(a * b) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h5
  have p1 : (a' * a + b' * b) * (a * b) = 0 := by
    calc _ = a' * (a * a) * b + b' * (b * a) * b := by noncomm_ring
      _ = 0 := by rw [h6, e5]; calc _ = -(b' * a * (b * b)) := by noncomm_ring
                    _ = 0 := by rw [h7]; simp
  have p2 : a * b * (a' * a + b' * b) = 2 * (a * b) := by
    calc _ = a * (b * a') * a + a * (b * b') * b := by noncomm_ring
      _ = -(a * a' * (b * a)) + a * b - a * b' * (b * b) := by rw [e4, e2]; noncomm_ring
      _ = (1 - a' * a) * (a * b) + a * b := by rw [e1, e5, h7]; noncomm_ring
      _ = 2 * (a * b) - a' * (a * a) * b := by noncomm_ring
      _ = _ := by rw [h6]; simp
  rw [p1, p2, zero_sub]

/-- The hypotheses on `N` and `P` hold in a two-level model with an empty state and a pair, where
    `P ≠ 0`. The empty state `φ` is invariant under `N` and under the sign change `α`, with `α P = −P`. -/
theorem exists_pair_model : ∃ (N P : Matrix (Fin 2) (Fin 2) ℂ) (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ)
    (α : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ),
    star N = N ∧ N * P - P * N = -(2 * P) ∧ P ≠ 0 ∧
      φ 1 = 1 ∧ (∀ x, φ (N * x - x * N) = 0) ∧ (∀ x, φ (α x) = φ x) ∧ α P = -P := by
  refine ⟨!![0, 0; 0, 2], !![0, 1; 0, 0], Matrix.entryLinearMap ℂ ℂ 0 0,
    fun x => !![1, 0; 0, -1] * x * !![1, 0; 0, -1], ?_, ?_, fun h => ?_, ?_, fun x => ?_, fun x => ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.ofNat_apply]
  · simpa using congrFun (congrFun h 0) 1
  · simp
  · simp [Matrix.mul_apply, Fin.sum_univ_two, -Matrix.cons_mul]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, -Matrix.cons_mul]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

end Operators

section States
variable {A : Type*} [Ring A] [Algebra ℂ A] {P : A}

/-- **A symmetric state has no Majorana condensate.** `δ` is the infinitesimal action of lepton number,
    for example `δ x = N x − x N`, and `φ` is a state that it leaves unchanged. -/
theorem expectation_eq_zero (φ : A →ₗ[ℂ] ℂ) (δ : A → A) (hφ : ∀ x, φ (δ x) = 0)
    (hP : δ P = -(2 * P)) : φ P = 0 := by
  have h := hφ P
  rw [hP, map_neg, two_mul, map_add] at h
  linear_combination -(1 / 2) * h

/-- **The same for a discrete symmetry.** If a symmetry `α` of the state changes the sign of `P`, the
    condensate is zero. -/
theorem expectation_eq_zero_of_odd (φ : A →ₗ[ℂ] ℂ) (α : A → A) (hφ : ∀ x, φ (α x) = φ x)
    (hP : α P = -P) : φ P = 0 := by
  have h := hφ P
  rw [hP, map_neg] at h
  linear_combination -(1 / 2) * h

/-- If a symmetry multiplies both fermion modes by a number `c` with `c² = −1`, it changes the sign of the
    pair operator. This is the generator of `ℤ₄`. -/
theorem pair_odd_of_quarter_turn {a b : A} (α : A →ₐ[ℂ] A) {c : ℂ} (hc : c ^ 2 = -1)
    (ha : α a = c • a) (hb : α b = c • b) : α (a * b) = -(a * b) := by
  rw [map_mul, ha, hb, smul_mul_smul_comm, ← sq, hc, neg_one_smul]

end States

/-- The one-loop potential as a function of a complex gap. It depends only on the modulus. -/
def pairingPotential (G Λ N : ℝ) (Δ : ℂ) : ℝ := effectivePotential G Λ N ‖Δ‖

/-- A lepton-number rotation by `α` turns the gap by `2α` and leaves the potential unchanged. -/
theorem pairingPotential_rotate (G Λ N α : ℝ) (Δ : ℂ) :
    pairingPotential G Λ N (Complex.exp ((2 * α : ℝ) * Complex.I) * Δ) =
      pairingPotential G Λ N Δ := by
  rw [pairingPotential, pairingPotential, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **Above the critical coupling the minima of the invariant potential form a circle that does not
contain zero.** -/
theorem exists_minimum_circle {G Λ N : ℝ} (hΛ : 0 < Λ) (hN : 0 < N)
    (hlt : ADWMechanism.critical_coupling Λ N < G) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ Δ : ℂ, IsMinOn (pairingPotential G Λ N) Set.univ Δ ↔ ‖Δ‖ = C₀ := by
  obtain ⟨C₀, h₀, -, -, hmin⟩ := exists_minimum hΛ hN hlt
  refine ⟨C₀, h₀, fun Δ => ⟨fun h => ?_, fun h z _ => ?_⟩⟩
  · by_contra hne
    have h1 := hmin ‖Δ‖ (by rwa [abs_norm])
    have h2 := h (Set.mem_univ (C₀ : ℂ))
    simp only [Set.mem_ofPred_eq, pairingPotential, Complex.norm_real, norm_of_nonneg h₀.le] at h2
    exact absurd h2 (not_le.2 h1)
  · simp only [Set.mem_ofPred_eq, pairingPotential, h]
    rcases eq_or_ne ‖z‖ C₀ with hz | hz
    · rw [hz]
    · exact (hmin ‖z‖ (by rwa [abs_norm])).le

/-- **The minima break the symmetry.** A minimum exists, and every rotation that changes the phase of
    the gap sends each minimum to a different minimum. -/
theorem broken_in_mean_field {G Λ N : ℝ} (hΛ : 0 < Λ) (hN : 0 < N)
    (hlt : ADWMechanism.critical_coupling Λ N < G) :
    (∃ Δ, IsMinOn (pairingPotential G Λ N) Set.univ Δ) ∧
    ∀ Δ, IsMinOn (pairingPotential G Λ N) Set.univ Δ → ∀ α : ℝ,
      Complex.exp ((2 * α : ℝ) * Complex.I) ≠ 1 →
      IsMinOn (pairingPotential G Λ N) Set.univ (Complex.exp ((2 * α : ℝ) * Complex.I) * Δ) ∧
      Complex.exp ((2 * α : ℝ) * Complex.I) * Δ ≠ Δ := by
  obtain ⟨C, hC, h⟩ := exists_minimum_circle hΛ hN hlt
  refine ⟨⟨(C : ℂ), (h _).2 (by simp [abs_of_pos hC])⟩, fun Δ hm α hα => ⟨(h _).2 ?_, fun he => ?_⟩⟩
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (h _).1 hm
  · have h0 : Δ ≠ 0 := fun h0 => by
      have := (h _).1 hm
      rw [h0, norm_zero] at this
      exact hC.ne this
    exact hα (mul_right_cancel₀ h0 (by rwa [one_mul]))

/-! ## The size of the mass -/

/-- `log (1 + e^s) ≤ log 2 + s/2 + s²/8`. -/
theorem log_one_add_exp_le (s : ℝ) : log (exp s + 1) ≤ log 2 + s / 2 + s ^ 2 / 8 := by
  have h : exp s + 1 = 2 * exp (s / 2) * cosh (s / 2) := by
    rw [cosh_eq]
    have h1 : exp (s / 2) * exp (s / 2) = exp s := by rw [← exp_add]; ring_nf
    have h2 : exp (s / 2) * exp (-(s / 2)) = 1 := by rw [← exp_add]; simp
    linear_combination -h1 - h2
  rw [h, log_mul (by positivity) (cosh_pos _).ne', log_mul (by norm_num) (exp_pos _).ne', log_exp]
  have h3 := log_le_log (cosh_pos (s / 2)) (cosh_le_exp_half_sq (s / 2))
  rw [log_exp] at h3
  linarith

theorem slope_exp_lt {s : ℝ} (hs : 0 < s) : ADWEffectivePotential.slope (exp (-s)) < 1 / (1 + s) := by
  have h1 := log_one_add_exp_le s
  have h2 := log_two_lt_d9
  have h3 : 1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 ≤ exp s := by
    have := sum_le_exp_of_nonneg hs.le 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have h4 : (1 + s) * (log 2 + s / 2 + s ^ 2 / 8) < exp s := by
    have h5 : (1 + s) * log 2 < (1 + s) * 0.694 := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      linarith
    nlinarith [sq_nonneg (s ^ 2 + s / 2 - 2), sq_nonneg (s - 1.3), mul_pos hs hs,
      mul_nonneg hs.le (sq_nonneg (s - 1.3))]
  have h6 : 1 / exp (-s) = exp s := by rw [exp_neg, one_div, inv_inv]
  rw [ADWEffectivePotential.slope, h6, exp_neg, inv_mul_lt_iff₀ (exp_pos s), mul_one_div, lt_div_iff₀ (by positivity)]
  calc log (exp s + 1) * (1 + s) ≤ (log 2 + s / 2 + s ^ 2 / 8) * (1 + s) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ < exp s := by linarith

theorem slope_lt_one {u : ℝ} (hu : 0 < u) : ADWEffectivePotential.slope u < 1 := by
  have h : 1 / u ≠ 0 := by positivity
  have h1 := log_lt_sub_one_of_pos (show 0 < 1 / u + 1 by positivity) (by simpa using h)
  calc ADWEffectivePotential.slope u < u * (1 / u + 1 - 1) := mul_lt_mul_of_pos_left h1 hu
    _ = 1 := by field_simp; ring

/-- A positive solution of the gap equation needs a positive coupling. -/
theorem coupling_pos {G Λ N M : ℝ} (hΛ : 0 < Λ) (hN : 0 < N) (hM : 0 < M)
    (hgap : TetradGapEquation.gapOperator G N Λ M = M) : 0 < G := by
  have hI := TetradGapEquation.gapIntegral_pos M Λ hM.le hΛ
  unfold TetradGapEquation.gapOperator at hgap
  by_contra hG
  have : 0 ≤ (-G) * (N * M * TetradGapEquation.gapIntegral M Λ) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

/-- **Every mass has exactly one coupling that gives it.** The coupling is
    `G_c / (1 − x·log(1 + 1/x))` with `x = (M/Λ)²`, and it is above the critical one. So the statement
    that a mass comes from pairing does not restrict the mass. Its content is the value of `G`. -/
theorem gap_iff_coupling {G Λ N M : ℝ} (hΛ : 0 < Λ) (hN : 0 < N) (hM : 0 < M) :
    TetradGapEquation.gapOperator G N Λ M = M ↔
      G = ADWMechanism.critical_coupling Λ N / (1 - ADWEffectivePotential.slope ((M / Λ) ^ 2)) := by
  have h1 := slope_lt_one (show 0 < (M / Λ) ^ 2 by positivity)
  have hc := ADWMechanism.critical_coupling_pos hΛ hN
  suffices h : 0 < G → (TetradGapEquation.gapOperator G N Λ M = M ↔
      G = ADWMechanism.critical_coupling Λ N / (1 - ADWEffectivePotential.slope ((M / Λ) ^ 2))) from
    ⟨fun hg => (h (coupling_pos hΛ hN hM hg)).1 hg,
      fun hg => (h (hg ▸ div_pos hc (sub_pos.2 h1))).2 hg⟩
  intro hG
  rw [gap_iff_slope hG hΛ hN hM, eq_div_iff (sub_pos.2 h1).ne']
  constructor
  · intro h
    rw [h]
    field_simp
    ring
  · intro h
    rw [← h]
    field_simp
    ring

theorem critical_lt_coupling {Λ N M : ℝ} (hΛ : 0 < Λ) (hN : 0 < N) (hM : 0 < M) :
    ADWMechanism.critical_coupling Λ N <
      ADWMechanism.critical_coupling Λ N / (1 - ADWEffectivePotential.slope ((M / Λ) ^ 2)) := by
  have hc := ADWMechanism.critical_coupling_pos hΛ hN
  have hu : 0 < (M / Λ) ^ 2 := by positivity
  have h1 := slope_lt_one hu
  have h2 : 0 < ADWEffectivePotential.slope ((M / Λ) ^ 2) := lt_trans (by positivity) (lt_slope hu)
  rw [lt_div_iff₀ (sub_pos.2 h1)]
  nlinarith

/-- A positive solution of the gap equation needs a coupling above the critical one. -/
theorem critical_lt_of_gap {G Λ N M : ℝ} (hΛ : 0 < Λ) (hN : 0 < N) (hM : 0 < M)
    (hgap : TetradGapEquation.gapOperator G N Λ M = M) : ADWMechanism.critical_coupling Λ N < G :=
  (critical_lt_coupling hΛ hN hM).trans_eq ((gap_iff_coupling hΛ hN hM).1 hgap).symm

/-- **The exponential formula is smaller than the solution of the gap equation at every coupling that
has one.** -/
theorem exponential_lt_gap {G Λ N M : ℝ} (hΛ : 0 < Λ) (hN : 0 < N) (hM : 0 < M)
    (hgap : TetradGapEquation.gapOperator G N Λ M = M) :
    Λ * exp (-1 / (2 * (G / ADWMechanism.critical_coupling Λ N - 1))) < M := by
  have hc := ADWMechanism.critical_coupling_pos hΛ hN
  have hlt := critical_lt_of_gap hΛ hN hM hgap
  have hG := hc.trans hlt
  set c := ADWMechanism.critical_coupling Λ N
  have ht : 0 < G / c - 1 := sub_pos.2 ((one_lt_div hc).2 hlt)
  have h1 := (gap_iff_slope hG hΛ hN hM).1 hgap
  have h2 := slope_exp_lt (inv_pos.2 ht)
  have h3 : 1 / (1 + (G / c - 1)⁻¹) = 1 - c / G := by
    have : G - c ≠ 0 := (sub_pos.2 hlt).ne'
    field_simp
    ring
  rw [h3, ← h1] at h2
  have h4 : exp (-(G / c - 1)⁻¹) < (M / Λ) ^ 2 :=
    (slope_strictMonoOn.lt_iff_lt (exp_pos _) (show 0 < (M / Λ) ^ 2 by positivity)).1 h2
  have h5 : exp (-(G / c - 1)⁻¹) = exp (-1 / (2 * (G / c - 1))) ^ 2 := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    field_simp
  rw [h5] at h4
  rw [mul_comm]
  exact (lt_div_iff₀ hΛ).1 (lt_of_pow_lt_pow_left₀ 2 (by positivity) h4)

/-- **The mass is below the cutoff exactly when the coupling is below `G_c/(1 − log 2)`,** which is about
    3.26 times the critical one. This is `TetradGapEquation.positive_fixed_cutoff_trichotomy` in terms of
    the critical coupling. -/
theorem lt_cutoff_iff {G Λ N M : ℝ} (hΛ : 0 < Λ) (hN : 0 < N) (hM : 0 < M)
    (hgap : TetradGapEquation.gapOperator G N Λ M = M) :
    M < Λ ↔ G < ADWMechanism.critical_coupling Λ N / (1 - log 2) := by
  rw [← TetradGapEquation.criticalCoupling_eq_adw Λ N hΛ hN,
    ← TetradGapEquation.cutoffCoupling_eq_critical_div Λ N hΛ]
  exact (TetradGapEquation.positive_fixed_cutoff_trichotomy G N Λ M (coupling_pos hΛ hN hM hgap) hN hΛ hM
    hgap).1

/-- **A mass at one percent of the cutoff needs a coupling within 0.11 percent of the critical one.** -/
theorem coupling_lt_of_mass_le {G Λ N M : ℝ} (hΛ : 0 < Λ) (hN : 0 < N) (hM : 0 < M)
    (hle : M ≤ Λ / 100) (hgap : TetradGapEquation.gapOperator G N Λ M = M) :
    G < 1.0011 * ADWMechanism.critical_coupling Λ N := by
  have hc := ADWMechanism.critical_coupling_pos hΛ hN
  have hu : 0 < (M / Λ) ^ 2 := by positivity
  have hx : (M / Λ) ^ 2 ≤ 0.0001 := by
    have : M / Λ ≤ 0.01 := by rw [div_le_iff₀ hΛ]; linarith
    calc (M / Λ) ^ 2 ≤ 0.01 ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      _ = 0.0001 := by norm_num
  have h1 : ADWEffectivePotential.slope 0.0001 < 0.001 := by
    have h2 : log (1 / 0.0001 + 1) < 10 := by
      rw [log_lt_iff_lt_exp (by norm_num)]
      calc (1 / 0.0001 + 1 : ℝ) < 2.7 ^ 10 := by norm_num
        _ < exp 1 ^ 10 := pow_lt_pow_left₀ (by linarith [exp_one_gt_d9]) (by norm_num) (by norm_num)
        _ = exp 10 := by rw [← exp_nat_mul]; norm_num
    rw [ADWEffectivePotential.slope]
    linarith
  have h3 : ADWEffectivePotential.slope ((M / Λ) ^ 2) < 0.001 :=
    (slope_strictMonoOn.monotoneOn hu (show (0 : ℝ) < 0.0001 by norm_num) hx).trans_lt h1
  rw [(gap_iff_coupling hΛ hN hM).1 hgap, div_lt_iff₀ (by linarith)]
  nlinarith

end SKEFTHawking.LeptonNumberPairing
