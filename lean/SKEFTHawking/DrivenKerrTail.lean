import SKEFTHawking.LindbladCPSemigroup
import SKEFTHawking.LossyPairWarm
import SKEFTHawking.QuantumNetwork.DiamondNormAttainment
import SKEFTHawking.DKMBootstrap.PolaritonF3Bound
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Occupation of a driven lossy mode with any number-diagonal nonlinearity

The model is one bosonic mode with the Hamiltonian `H / ℏ = f(N) + F a† + F* a` and one-photon
loss at rate `γ`, in Lindblad form
`ρ' = -i [H / ℏ, ρ] + γ (a ρ a† - (N ρ + ρ N) / 2)`.
Here `f` is an arbitrary real sequence. It contains the detuning and the Kerr term
`Δ n + U n (n - 1) / 2` (`kerrLevel`). The drive `F` is complex, so `F (a + a†)` is the case of
real `F`, and `i (F a† - F* a)` is the same model with `i F` in place of `F`. The quantities `f`,
`F` and `γ` are angular frequencies, and `γ` is the loss rate of the occupation. The bath is at
zero temperature.

The number-diagonal terms drop out of the equations for the populations `p n`. In a stationary
state the net current between the levels `n` and `n + 1` therefore vanishes, and positivity of
the density matrix turns this into `(n + 1) p (n + 1) ≤ R p n` with `R = (2 |F| / γ)²`. This is the
recursion of the Poisson law of mean `R`, as an inequality.

* `succ_mul_occupation_le`: the recursion.
* `stationary_tsum_le_poisson`: every nondecreasing function of the occupation has a mean at most
  its Poisson mean. `stationary_occupation_le`, `stationary_factorialMoment_le`,
  `stationary_exp_le` and `stationary_tail_le` are the consequences for the mean, the factorial
  and exponential moments and the tail.
* `truncated_sum_le_poisson`, `truncated_occupation_le`, `truncated_tail_le`: the same bounds
  for the model on the levels `0, …, L`, with constants that do not depend on `L`.
* `trace_numberOp_generator`, `norm_sq_trace_raising_le`, `sqrt_occupation_propagator_le`: the
  equation for the mean occupation, the bound on the amplitude, and the bound at finite time.
* `exists_truncated_stationary`, `exists_stationary_densityArray`: stationary states exist for
  every `f`, at every cutoff and on the whole ladder, so the bounds are not empty.
* `coherentArray_attains`: for `f = 0` a coherent state has exactly the Poisson populations.
* `kerr_commutator_seminorm_le`: in the seminorm of a stationary state the `k`-th nested commutator
  of `a` with the Kerr Hamiltonian, in units of any rate `ν`, is at most
  `C k! (2 (|Δ| + |U|) / ν)^k` with `C = commutatorConst R`.
* `kerr_commutator_isBounded`: the nested commutators of `a / commutatorConst R` satisfy the
  predicate `IsBoundedByPolaritonPumpScale` of `PolaritonF3Bound.lean` at `n_max = R`. Both the
  normalisation and the rate `2 (|Δ| + |U|) / √R` are chosen to give the growth constant `√R`;
  another rate gives another `n_max`.

On the whole ladder a state is an array of matrix elements, and stationary means that every
matrix element of the master equation vanishes. Each of these equations has finitely many terms.
No semigroup on an infinite-dimensional space is constructed, uniqueness of the stationary state
is not proved, and no relaxation toward it is claimed. The bounds are upper bounds: the
occupation statistics of a Kerr mode are in general not Poissonian. `F` and `γ` are parameters
of the model, and no value of an experiment is used.
-/

namespace SKEFTHawking.DrivenKerrTail

open Matrix Filter Topology
open SKEFTHawking.OpenSystems SKEFTHawking.QuantumNetwork SKEFTHawking.LossyPairWarm
open scoped ComplexOrder

noncomputable section

/-! ## The master equation as an array of matrix elements -/

/-- The occupation scale `(2 |F| / γ)²` of a mode with drive amplitude `F` and loss rate `γ`. -/
def pumpScale (γ : ℝ) (F : ℂ) : ℝ := (2 * ‖F‖ / γ) ^ 2

/-- Matrix elements `⟨m| ρ' |n⟩` of the master equation with level Hamiltonian `f(N)`, drive
`F a† + F* a` and loss rate `γ`, for an array `ρ` of matrix elements on the whole number ladder.
At `m = 0` the term with `m - 1` has the factor `√0 = 0`, and likewise for `n`. -/
def arrayGenerator (γ : ℝ) (f : ℕ → ℝ) (F : ℂ) (ρ : Matrix ℕ ℕ ℂ) : Matrix ℕ ℕ ℂ := fun m n =>
  -Complex.I * (((f m : ℂ) - f n) * ρ m n +
      F * (√(m : ℝ) : ℝ) * ρ (m - 1) n + star F * (√((m : ℝ) + 1) : ℝ) * ρ (m + 1) n -
      F * (√((n : ℝ) + 1) : ℝ) * ρ m (n + 1) - star F * (√(n : ℝ) : ℝ) * ρ m (n - 1)) +
    γ * ((√((m : ℝ) + 1) : ℝ) * (√((n : ℝ) + 1) : ℝ) * ρ (m + 1) (n + 1) -
      ((m : ℂ) + n) / 2 * ρ m n)

/-- Net probability current from the level `n` to the level `n + 1`: the coherent transfer by the
drive minus the loss `γ (n + 1) p (n + 1)`. -/
def numberFlux (γ : ℝ) (F : ℂ) (ρ : Matrix ℕ ℕ ℂ) (n : ℕ) : ℝ :=
  2 * √((n : ℝ) + 1) * (F * ρ n (n + 1)).im - γ * (n + 1) * (ρ (n + 1) (n + 1)).re

/-- The occupation scale is nonnegative. -/
theorem pumpScale_nonneg (γ : ℝ) (F : ℂ) : 0 ≤ pumpScale γ F := sq_nonneg _

private theorem arrayGenerator_zero_re {γ : ℝ} {f : ℕ → ℝ} {F : ℂ} {ρ : Matrix ℕ ℕ ℂ}
    (hh : ∀ n, ρ (n + 1) n = star (ρ n (n + 1))) :
    (arrayGenerator γ f F ρ 0 0).re = -numberFlux γ F ρ 0 := by
  have h := hh 0
  simp only [zero_add] at h
  simp [arrayGenerator, numberFlux, h]
  ring

private theorem arrayGenerator_succ_re {γ : ℝ} {f : ℕ → ℝ} {F : ℂ} {ρ : Matrix ℕ ℕ ℂ}
    (hh : ∀ n, ρ (n + 1) n = star (ρ n (n + 1))) (n : ℕ) :
    (arrayGenerator γ f F ρ (n + 1) (n + 1)).re =
      numberFlux γ F ρ n - numberFlux γ F ρ (n + 1) := by
  have hs : √((n : ℝ) + 1 + 1) * √((n : ℝ) + 1 + 1) = (n : ℝ) + 1 + 1 :=
    Real.mul_self_sqrt (by positivity)
  have h2 := hh (n + 1)
  rw [arrayGenerator, numberFlux, numberFlux, Nat.add_sub_cancel, hh n, h2, sub_self]
  simp only [Complex.star_def, Nat.cast_add, Nat.cast_one, zero_mul, zero_add]
  rw [← Complex.ofReal_mul, hs]
  simp
  ring

/-- Without a current between neighbouring levels the populations satisfy the Poisson recursion
as an inequality. -/
private theorem succ_le_of_flux {γ : ℝ} {F : ℂ} {ρ : Matrix ℕ ℕ ℂ} (hγ : 0 < γ) (n : ℕ)
    (hp0 : 0 ≤ (ρ n n).re) (hp : 0 ≤ (ρ (n + 1) (n + 1)).re)
    (hm : ‖ρ n (n + 1)‖ ^ 2 ≤ (ρ n n).re * (ρ (n + 1) (n + 1)).re)
    (h : numberFlux γ F ρ n = 0) :
    ((n : ℝ) + 1) * (ρ (n + 1) (n + 1)).re ≤ pumpScale γ F * (ρ n n).re := by
  have hs : √((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hs0 : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have him : (F * ρ n (n + 1)).im ≤ ‖F‖ * ‖ρ n (n + 1)‖ := by
    rw [← norm_mul]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  rw [numberFlux, sub_eq_zero] at h
  generalize (ρ (n + 1) (n + 1)).re = q at *
  generalize (ρ n n).re = p at *
  generalize ‖ρ n (n + 1)‖ = z at *
  generalize (F * ρ n (n + 1)).im = w at *
  generalize √((n : ℝ) + 1) = s at *
  rw [← hs] at h ⊢
  -- `γ s q = 2 w` after one factor `s` cancels
  have h1 : γ * s * q = 2 * w := by
    have : s * (γ * s * q) = s * (2 * w) := by linear_combination -h
    exact mul_left_cancel₀ hs0.ne' this
  have h2 : (γ * s * q) ^ 2 ≤ (2 * ‖F‖) ^ 2 * (p * q) := by
    calc
      (γ * s * q) ^ 2 ≤ (2 * (‖F‖ * z)) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [h1]
        linarith
      _ = (2 * ‖F‖) ^ 2 * z ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
  rcases hp.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact mul_nonneg (sq_nonneg _) hp0
  · rw [pumpScale, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ h0
    linarith

/-- The part of positivity that the recursion uses. -/
private structure NearPositive (ρ : Matrix ℕ ℕ ℂ) : Prop where
  herm : ∀ n, ρ (n + 1) n = star (ρ n (n + 1))
  nonneg : ∀ n, 0 ≤ (ρ n n).re
  minor : ∀ n, ‖ρ n (n + 1)‖ ^ 2 ≤ (ρ n n).re * (ρ (n + 1) (n + 1)).re

private theorem minor_le {ι : Type*} {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (i j : ι) :
    ‖ρ i j‖ ^ 2 ≤ (ρ i i).re * (ρ j j).re := by
  have h := (hρ.submatrix ![i, j]).det_nonneg
  have hd (k : ι) : ρ k k = ((ρ k k).re : ℂ) := by
    have := hρ.1.apply k k
    exact (Complex.conj_eq_iff_re.1 this).symm
  rw [Matrix.det_fin_two] at h
  simp only [submatrix_apply, cons_val_zero, cons_val_one] at h
  rw [← hρ.1.apply j i, Complex.star_def, Complex.mul_conj, hd i, hd j, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.zero_le_real, Complex.normSq_eq_norm_sq, sub_nonneg] at h
  exact h

private theorem diag_re_nonneg {ι : Type*} {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (i : ι) :
    0 ≤ (ρ i i).re := (Complex.le_def.1 (hρ.diag_nonneg (i := i))).1

private theorem nearPositive {ρ : Matrix ℕ ℕ ℂ} (hρ : ρ.PosSemidef) : NearPositive ρ :=
  ⟨fun _ => (hρ.1.apply _ _).symm, diag_re_nonneg hρ, fun _ => minor_le hρ _ _⟩

private theorem flux_eq_zero {γ : ℝ} {f : ℕ → ℝ} {F : ℂ} {ρ : Matrix ℕ ℕ ℂ}
    (hh : ∀ n, ρ (n + 1) n = star (ρ n (n + 1)))
    (h : ∀ n, (arrayGenerator γ f F ρ n n).re = 0) (n : ℕ) : numberFlux γ F ρ n = 0 := by
  induction n with
  | zero => simpa [arrayGenerator_zero_re hh] using h 0
  | succ n ih =>
    have := h (n + 1)
    rw [arrayGenerator_succ_re hh, ih] at this
    linarith

private theorem core_succ_le {γ : ℝ} {f : ℕ → ℝ} {F : ℂ} {ρ : Matrix ℕ ℕ ℂ} (hγ : 0 < γ)
    (hρ : NearPositive ρ) (h : ∀ n, (arrayGenerator γ f F ρ n n).re = 0) (n : ℕ) :
    ((n : ℝ) + 1) * (ρ (n + 1) (n + 1)).re ≤ pumpScale γ F * (ρ n n).re :=
  succ_le_of_flux hγ n (hρ.nonneg _) (hρ.nonneg _) (hρ.minor n) (flux_eq_zero hρ.herm h n)

/-! ## Comparison with the Poisson law -/

/-- The Poisson probability `e^{-R} R^n / n!`. -/
def poissonWeight (R : ℝ) (n : ℕ) : ℝ := Real.exp (-R) * (R ^ n / n.factorial)

/-- For `R ≥ 0` these are the probabilities of Mathlib's Poisson distribution with rate `R`. -/
theorem poissonWeight_eq_poissonMeasure {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    poissonWeight R n = (ProbabilityTheory.poissonMeasure R.toNNReal).real {n} := by
  rw [ProbabilityTheory.poissonMeasure_real_singleton, Real.coe_toNNReal R hR, poissonWeight,
    mul_div_assoc]

/-- Poisson probabilities are nonnegative. -/
theorem poissonWeight_nonneg {R : ℝ} (hR : 0 ≤ R) (n : ℕ) : 0 ≤ poissonWeight R n := by
  unfold poissonWeight
  positivity

/-- The Poisson recursion `(n + 1) q (n + 1) = R q n`. -/
theorem poissonWeight_succ (R : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * poissonWeight R (n + 1) = R * poissonWeight R n := by
  have h : ((n.factorial : ℝ)) ≠ 0 := by positivity
  have h' : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [poissonWeight, poissonWeight, Nat.factorial_succ]
  push_cast
  field_simp
  ring

private theorem hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- The Poisson probabilities sum to one. -/
theorem hasSum_poissonWeight (R : ℝ) : HasSum (poissonWeight R) 1 := by
  have h := (hasSum_pow_div_factorial R).mul_left (Real.exp (-R))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h

/-- Probabilities that satisfy the Poisson recursion as an inequality have a decreasing
likelihood ratio to the Poisson law. -/
private theorem cross_le {p : ℕ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ n : ℕ, ((n : ℝ) + 1) * p (n + 1) ≤ R * p n) {i j : ℕ} (hij : i ≤ j) :
    p j * poissonWeight R i ≤ p i * poissonWeight R j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    refine le_of_mul_le_mul_left ?_ hj
    calc
      ((j : ℝ) + 1) * (p (j + 1) * poissonWeight R i)
          = ((j : ℝ) + 1) * p (j + 1) * poissonWeight R i := by ring
      _ ≤ R * p j * poissonWeight R i :=
        mul_le_mul_of_nonneg_right (h j) (poissonWeight_nonneg hR i)
      _ = R * (p j * poissonWeight R i) := by ring
      _ ≤ R * (p i * poissonWeight R j) := mul_le_mul_of_nonneg_left ih hR
      _ = p i * (R * poissonWeight R j) := by ring
      _ = p i * (((j : ℝ) + 1) * poissonWeight R (j + 1)) := by rw [poissonWeight_succ]
      _ = _ := by ring

private theorem hasSum_prod {a b : ℕ → ℝ} {A B : ℝ} (ha : HasSum a A) (hb : HasSum b B) :
    HasSum (fun x : ℕ × ℕ => a x.1 * b x.2) (A * B) :=
  ha.mul hb (summable_mul_of_summable_norm ha.summable.norm hb.summable.norm)

/-- **Poisson domination.** Let the probabilities `p n` satisfy `(n + 1) p (n + 1) ≤ R p n`. Then
the mean of every nondecreasing function is at most its mean in the Poisson law of mean `R`. -/
theorem tsum_le_poisson {p : ℕ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hp : ∀ n, 0 ≤ p n) (h1 : HasSum p 1)
    (h : ∀ n : ℕ, ((n : ℝ) + 1) * p (n + 1) ≤ R * p n) {g : ℕ → ℝ} (hg : Monotone g)
    (hs : Summable fun n => g n * poissonWeight R n) :
    (Summable fun n => g n * p n) ∧ ∑' n, g n * p n ≤ ∑' n, g n * poissonWeight R n := by
  have hq := hasSum_poissonWeight R
  have hle (n : ℕ) : p n ≤ p 0 * Real.exp R * poissonWeight R n := by
    have h0 := cross_le hR h (Nat.zero_le n)
    have he : Real.exp R * poissonWeight R 0 = 1 := by
      simp [poissonWeight, ← Real.exp_add]
    calc
      p n = Real.exp R * (p n * poissonWeight R 0) := by linear_combination (-p n) * he
      _ ≤ Real.exp R * (p 0 * poissonWeight R n) :=
        mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
      _ = _ := by ring
  have hgp : Summable fun n => g n * p n := by
    refine (hs.norm.mul_left (p 0 * Real.exp R)).of_norm_bounded fun n => ?_
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hp n),
      Real.norm_of_nonneg (poissonWeight_nonneg hR n)]
    calc
      ‖g n‖ * p n ≤ ‖g n‖ * (p 0 * Real.exp R * poissonWeight R n) :=
        mul_le_mul_of_nonneg_left (hle n) (norm_nonneg _)
      _ = _ := by ring
  refine ⟨hgp, ?_⟩
  have hD := (((hasSum_prod hgp.hasSum hq).sub (hasSum_prod hs.hasSum h1)).sub
    (hasSum_prod h1 hs.hasSum)).add (hasSum_prod hq hgp.hasSum)
  have hneg := hasSum_le (fun x : ℕ × ℕ => ?_) hD hasSum_zero
  · linarith
  · rcases x with ⟨i, j⟩
    simp only
    have hk : g i * p i * poissonWeight R j - g i * poissonWeight R i * p j -
        p i * (g j * poissonWeight R j) + poissonWeight R i * (g j * p j) =
        (g i - g j) * (p i * poissonWeight R j - p j * poissonWeight R i) := by ring
    rw [hk]
    rcases le_total i j with hij | hij
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hg hij))
        (sub_nonneg.2 (cross_le hR h hij))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hg hij))
        (sub_nonpos.2 (cross_le hR h hij))

/-- The Poisson tail beyond its mean, `P(N ≥ m) ≤ e^{-R} (e R / m)^m` for `m ≥ R`. -/
private theorem poisson_tail {R : ℝ} (hR : 0 ≤ R) {m : ℕ} (hm : R ≤ m) :
    ∑' n, (if m ≤ n then 1 else 0) * poissonWeight R n ≤
      Real.exp (-R) * (Real.exp 1 * R / m) ^ m := by
  have hq := hasSum_poissonWeight R
  have hs : HasSum (fun n : ℕ => Real.exp (-R) * (R / m) ^ m * ((m : ℝ) ^ n / n.factorial))
      (Real.exp (-R) * (R / m) ^ m * Real.exp m) := (hasSum_pow_div_factorial _).mul_left _
  have hle (n : ℕ) : (if m ≤ n then 1 else 0) * poissonWeight R n ≤
      Real.exp (-R) * (R / m) ^ m * ((m : ℝ) ^ n / n.factorial) := by
    split_ifs with h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have hk : R ^ (m + k) ≤ (R / m) ^ m * (m : ℝ) ^ (m + k) := by
        rcases m.eq_zero_or_pos with rfl | h0
        · simp only [zero_add, pow_zero, one_mul]
          exact pow_le_pow_left₀ hR hm k
        · have hm0 : (m : ℝ) ≠ 0 := by positivity
          rw [pow_add, pow_add, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hm0]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hm k) (by positivity)
      rw [one_mul, poissonWeight, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hk (by positivity)
    · rw [zero_mul]
      positivity
  have hsum : Summable fun n => (if m ≤ n then 1 else 0) * poissonWeight R n :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (by split_ifs <;> norm_num)
      (poissonWeight_nonneg hR n)) hle hs.summable
  refine (hasSum_le hle hsum.hasSum hs).trans_eq ?_
  rw [mul_assoc, show Real.exp 1 * R / m = R / m * Real.exp 1 by ring, mul_pow,
    ← Real.exp_natCast_mul, mul_one]

/-! ### Moments of the Poisson law -/

private theorem hasSum_descFactorial_poisson (R : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => (n.descFactorial k : ℝ) * poissonWeight R n) (R ^ k) := by
  induction k with
  | zero => simpa using hasSum_poissonWeight R
  | succ k ih =>
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.zero_descFactorial_succ, Nat.cast_zero, zero_mul,
      sub_zero]
    rw [pow_succ']
    refine (ih.mul_left R).congr_fun fun n => ?_
    rw [Nat.succ_descFactorial_succ]
    push_cast
    linear_combination (n.descFactorial k : ℝ) * poissonWeight_succ R n

private theorem hasSum_exp_poisson (R s : ℝ) :
    HasSum (fun n : ℕ => Real.exp (s * n) * poissonWeight R n)
      (Real.exp (R * (Real.exp s - 1))) := by
  have h := (hasSum_pow_div_factorial (R * Real.exp s)).mul_left (Real.exp (-R))
  rw [← Real.exp_add, show -R + R * Real.exp s = R * (Real.exp s - 1) by ring] at h
  refine h.congr_fun fun n => ?_
  rw [poissonWeight, mul_comm s, Real.exp_natCast_mul, mul_pow]
  ring

private theorem hasSum_mul_exp_poisson (R : ℝ) :
    HasSum (fun n : ℕ => n * Real.exp n * poissonWeight R n)
      (R * Real.exp 1 * Real.exp (R * (Real.exp 1 - 1))) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine ((hasSum_exp_poisson R 1).mul_left (R * Real.exp 1)).congr_fun fun n => ?_
  rw [one_mul]
  push_cast
  rw [Real.exp_add]
  linear_combination (Real.exp n * Real.exp 1) * poissonWeight_succ R n

/-! ## Stationary density arrays -/

/-- A density matrix on the whole number ladder, as an array of matrix elements: positive
semidefinite on finitely supported vectors, with a diagonal of sum one. -/
structure IsDensityArray (ρ : Matrix ℕ ℕ ℂ) : Prop where
  posSemidef : ρ.PosSemidef
  hasSum_diag : HasSum (fun n => (ρ n n).re) 1

variable {γ : ℝ} {f : ℕ → ℝ} {F : ℂ} {ρ : Matrix ℕ ℕ ℂ}

/-- **The occupation recursion.** In a positive stationary array the populations satisfy
`(n + 1) p (n + 1) ≤ (2 |F| / γ)² p n`, for every level function `f`. No normalization or
summability is assumed. -/
theorem succ_mul_occupation_le (hγ : 0 < γ) (hρ : ρ.PosSemidef)
    (h : arrayGenerator γ f F ρ = 0) (n : ℕ) :
    ((n : ℝ) + 1) * (ρ (n + 1) (n + 1)).re ≤ pumpScale γ F * (ρ n n).re :=
  core_succ_le hγ (nearPositive hρ) (fun n => by rw [h]; simp) n

/-- **Without drive** all populations above the level `0` vanish in a positive stationary array. -/
theorem occupation_eq_zero_of_no_drive (hγ : 0 < γ) (hρ : ρ.PosSemidef)
    (h : arrayGenerator γ f 0 ρ = 0) (n : ℕ) : (ρ (n + 1) (n + 1)).re = 0 := by
  have h1 := succ_mul_occupation_le hγ hρ h n
  have h2 : pumpScale γ 0 = 0 := by simp [pumpScale]
  rw [h2, zero_mul] at h1
  have h3 := diag_re_nonneg hρ (n + 1)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h3]

private theorem core_tail {p : ℕ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hp : ∀ n, 0 ≤ p n)
    (h1 : HasSum p 1) (h : ∀ n : ℕ, ((n : ℝ) + 1) * p (n + 1) ≤ R * p n) {m : ℕ} (hm : R ≤ m) :
    ∑' n, (if m ≤ n then 1 else 0) * p n ≤ Real.exp (-R) * (Real.exp 1 * R / m) ^ m := by
  have hg : Monotone fun n : ℕ => if m ≤ n then (1 : ℝ) else 0 := by
    intro a b hab
    simp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hab) h2
    · exact zero_le_one
    · exact le_rfl
  refine (tsum_le_poisson hR hp h1 h hg ?_).2.trans (poisson_tail hR hm)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by split_ifs <;> norm_num)
    (poissonWeight_nonneg hR n)) (fun n => ?_) (hasSum_poissonWeight R).summable
  refine mul_le_of_le_one_left (poissonWeight_nonneg hR n) ?_
  split_ifs <;> norm_num

/-- **Poisson domination of the stationary populations.** In a stationary state the mean of every
nondecreasing function `g` of the occupation exists and is at most its mean in the Poisson law
of mean `(2 |F| / γ)²`, whenever the latter exists. The bound does not depend on `f`, hence not on
the detuning or the Kerr coefficient. -/
theorem stationary_tsum_le_poisson (hγ : 0 < γ) (hρ : IsDensityArray ρ)
    (h : arrayGenerator γ f F ρ = 0) {g : ℕ → ℝ} (hg : Monotone g)
    (hs : Summable fun n => g n * poissonWeight (pumpScale γ F) n) :
    (Summable fun n => g n * (ρ n n).re) ∧
      ∑' n, g n * (ρ n n).re ≤ ∑' n, g n * poissonWeight (pumpScale γ F) n :=
  tsum_le_poisson (pumpScale_nonneg γ F) (diag_re_nonneg hρ.posSemidef) hρ.hasSum_diag
    (succ_mul_occupation_le hγ hρ.posSemidef h) hg hs

private theorem descFactorial_mono (k : ℕ) : Monotone fun n : ℕ => (n.descFactorial k : ℝ) :=
  fun _ _ h => Nat.cast_le.2 (Nat.descFactorial_le k h)

/-- **Factorial moments.** In a stationary state `⟨N (N - 1) ⋯ (N - k + 1)⟩ ≤ (2 |F| / γ)^(2k)`. -/
theorem stationary_factorialMoment_le (hγ : 0 < γ) (hρ : IsDensityArray ρ)
    (h : arrayGenerator γ f F ρ = 0) (k : ℕ) :
    (Summable fun n => (n.descFactorial k : ℝ) * (ρ n n).re) ∧
      ∑' n, (n.descFactorial k : ℝ) * (ρ n n).re ≤ pumpScale γ F ^ k := by
  have hq := hasSum_descFactorial_poisson (pumpScale γ F) k
  have := stationary_tsum_le_poisson hγ hρ h (descFactorial_mono k) hq.summable
  rwa [hq.tsum_eq] at this

/-- **Mean occupation.** Every stationary state has a finite mean occupation, at most
`(2 |F| / γ)²`, for every detuning and every Kerr coefficient. -/
theorem stationary_occupation_le (hγ : 0 < γ) (hρ : IsDensityArray ρ)
    (h : arrayGenerator γ f F ρ = 0) :
    (Summable fun n : ℕ => (n : ℝ) * (ρ n n).re) ∧
      ∑' n : ℕ, (n : ℝ) * (ρ n n).re ≤ (2 * ‖F‖ / γ) ^ 2 := by
  simpa [pumpScale] using stationary_factorialMoment_le hγ hρ h 1

/-- **Exponential moments.** In a stationary state `⟨e^{s N}⟩ ≤ exp (R (e^s - 1))` for `s ≥ 0`, with
`R = (2 |F| / γ)²`. -/
theorem stationary_exp_le (hγ : 0 < γ) (hρ : IsDensityArray ρ)
    (h : arrayGenerator γ f F ρ = 0) {s : ℝ} (hs : 0 ≤ s) :
    (Summable fun n : ℕ => Real.exp (s * n) * (ρ n n).re) ∧
      ∑' n : ℕ, Real.exp (s * n) * (ρ n n).re ≤
        Real.exp (pumpScale γ F * (Real.exp s - 1)) := by
  have hq := hasSum_exp_poisson (pumpScale γ F) s
  have hg : Monotone fun n : ℕ => Real.exp (s * n) := fun a b hab =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hab) hs)
  have := stationary_tsum_le_poisson hγ hρ h hg hq.summable
  rwa [hq.tsum_eq] at this

/-- **Tail of the occupation.** In a stationary state `P(N ≥ m) ≤ e^{-R} (e R / m)^m` for
`m ≥ R = (2 |F| / γ)²`. For `0 < R` the right side is `exp (-m log (m / R) + m - R)`. Without drive
it vanishes for `m ≥ 1`, so all populations above `0` vanish
(`occupation_eq_zero_of_no_drive`). -/
theorem stationary_tail_le (hγ : 0 < γ) (hρ : IsDensityArray ρ)
    (h : arrayGenerator γ f F ρ = 0) {m : ℕ} (hm : pumpScale γ F ≤ m) :
    ∑' n, (if m ≤ n then 1 else 0) * (ρ n n).re ≤
      Real.exp (-pumpScale γ F) * (Real.exp 1 * pumpScale γ F / m) ^ m :=
  core_tail (pumpScale_nonneg γ F) (diag_re_nonneg hρ.posSemidef) hρ.hasSum_diag
    (succ_mul_occupation_le hγ hρ.posSemidef h) hm

/-! ## The coherent state of the linear mode -/

/-- Fock amplitudes `e^{-|α|²/2} αⁿ / √n!` of the coherent state. -/
def coherentAmp (α : ℂ) (n : ℕ) : ℂ :=
  (Real.exp (-‖α‖ ^ 2 / 2) : ℝ) * (α ^ n / (√(n.factorial : ℝ) : ℝ))

/-- The projection on the coherent state, as an array of matrix elements. -/
def coherentArray (α : ℂ) : Matrix ℕ ℕ ℂ := vecMulVec (coherentAmp α) (star (coherentAmp α))

private theorem coherentAmp_succ (α : ℂ) (n : ℕ) :
    ((√((n : ℝ) + 1) : ℝ) : ℂ) * coherentAmp α (n + 1) = α * coherentAmp α n := by
  have h1 : ((√(n.factorial : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  have h2 : ((√((n : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  rw [coherentAmp, coherentAmp, Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
  push_cast
  field_simp
  ring

private theorem coherentAmp_pred (α : ℂ) (n : ℕ) :
    α * ((√(n : ℝ) : ℝ) * coherentAmp α (n - 1)) = n * coherentAmp α n := by
  cases n with
  | zero => simp
  | succ n =>
    have hs : ((√((n : ℝ) + 1) : ℝ) : ℂ) * (√((n : ℝ) + 1) : ℝ) = (n : ℂ) + 1 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast
      rfl
    rw [Nat.add_sub_cancel]
    push_cast
    linear_combination (-((√((n : ℝ) + 1) : ℝ) : ℂ)) * coherentAmp_succ α n +
      coherentAmp α (n + 1) * hs

private theorem coherentArray_diag (α : ℂ) (n : ℕ) :
    (coherentArray α n n).re = poissonWeight (‖α‖ ^ 2) n := by
  have h : ((√(n.factorial : ℝ)) ^ 2) = n.factorial := Real.sq_sqrt (by positivity)
  have he : Real.exp (-‖α‖ ^ 2 / 2) ^ 2 = Real.exp (-‖α‖ ^ 2) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [coherentArray, vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq, coherentAmp, norm_mul, norm_div, norm_pow,
    Complex.norm_real, Complex.norm_real, mul_pow, div_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, he, h, poissonWeight, ← pow_mul, ← pow_mul, mul_comm n 2]

/-- The coherent state is a state, with Poisson populations of mean `|α|²`. -/
theorem isDensityArray_coherentArray (α : ℂ) : IsDensityArray (coherentArray α) :=
  ⟨posSemidef_vecMulVec_self_star _, by
    simpa only [coherentArray_diag] using hasSum_poissonWeight (‖α‖ ^ 2)⟩

/-- **The linear mode.** Without a Kerr term, at detuning `Δ`, the coherent state of amplitude
`α = -i F / (γ / 2 + i Δ)` is stationary. -/
theorem arrayGenerator_coherentArray {Δ : ℝ} (hγ : 0 < γ) :
    arrayGenerator γ (fun n => Δ * n) F
      (coherentArray (-Complex.I * F / (γ / 2 + Complex.I * Δ))) = 0 := by
  set α : ℂ := -Complex.I * F / (γ / 2 + Complex.I * Δ) with hα
  have hd : (γ / 2 + Complex.I * Δ : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    exact hγ.ne' this
  have h1 : -Complex.I * F = α * (γ / 2 + Complex.I * Δ) := by rw [hα, div_mul_cancel₀ _ hd]
  have h2 : Complex.I * star F = star α * (γ / 2 - Complex.I * Δ) := by
    have := congrArg star h1
    simpa [Complex.star_def, mul_comm, sub_eq_add_neg] using this
  ext m n
  have e1 := coherentAmp_succ α m
  have e2 := congrArg star (coherentAmp_succ α n)
  have e3 := coherentAmp_pred α m
  have e4 := congrArg star (coherentAmp_pred α n)
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, map_natCast] at e2 e4 h2
  simp only [arrayGenerator, coherentArray, vecMulVec_apply, Pi.star_apply, Complex.star_def,
    Matrix.zero_apply]
  push_cast
  generalize ((√(m : ℝ) : ℝ) : ℂ) = sm at *
  generalize ((√((m : ℝ) + 1) : ℝ) : ℂ) = sm' at *
  generalize ((√(n : ℝ) : ℝ) : ℂ) = sn at *
  generalize ((√((n : ℝ) + 1) : ℝ) : ℂ) = sn' at *
  generalize coherentAmp α (m + 1) = a' at *
  generalize coherentAmp α (m - 1) = a₀ at *
  generalize coherentAmp α m = a at *
  generalize (starRingEnd ℂ) (coherentAmp α (n + 1)) = b' at *
  generalize (starRingEnd ℂ) (coherentAmp α (n - 1)) = b₀ at *
  generalize (starRingEnd ℂ) (coherentAmp α n) = b at *
  generalize (starRingEnd ℂ) α = α' at *
  generalize (starRingEnd ℂ) F = F' at *
  linear_combination (sm * a₀ * b - sn' * a * b') * h1 + (sn * a * b₀ - sm' * a' * b) * h2 +
    (γ / 2 + Complex.I * Δ) * b * e3 - α' * (γ / 2 - Complex.I * Δ) * b * e1 -
    α * (γ / 2 + Complex.I * Δ) * a * e2 + (γ / 2 - Complex.I * Δ) * a * e4 +
    γ * sn' * b' * e1 + γ * α * a * e2

/-- **The occupation bound is attained.** For a resonant linear mode, `f = 0`, there is a
stationary state whose populations are the Poisson law of mean `(2 |F| / γ)²`. So the recursion,
the domination and the bound on the mean are equalities there, and the constant is optimal. -/
theorem coherentArray_attains (hγ : 0 < γ) (F : ℂ) :
    ∃ ρ : Matrix ℕ ℕ ℂ, IsDensityArray ρ ∧ arrayGenerator γ (fun _ => 0) F ρ = 0 ∧
      (∀ n, (ρ n n).re = poissonWeight (pumpScale γ F) n) ∧
      HasSum (fun n : ℕ => (n : ℝ) * (ρ n n).re) ((2 * ‖F‖ / γ) ^ 2) := by
  have hα : ‖-Complex.I * F / (γ / 2 + Complex.I * (0 : ℝ))‖ ^ 2 = pumpScale γ F := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, pumpScale,
      show (γ / 2 + Complex.I * (0 : ℝ) : ℂ) = ((γ / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    congr 1
    field_simp
  have hs := arrayGenerator_coherentArray (F := F) (Δ := 0) hγ
  simp only [zero_mul] at hs
  generalize -Complex.I * F / (γ / 2 + Complex.I * (0 : ℝ)) = α at hα hs
  have hd (n : ℕ) : (coherentArray α n n).re = poissonWeight (pumpScale γ F) n := by
    rw [← hα]
    exact coherentArray_diag _ n
  refine ⟨coherentArray α, isDensityArray_coherentArray α, hs, hd, ?_⟩
  have h := hasSum_descFactorial_poisson (pumpScale γ F) 1
  simp only [Nat.descFactorial_one, pow_one] at h
  simp only [hd]
  exact h

/-! ## The model cut off at the level `L` -/

/-- The Hamiltonian `f(N) + F a† + F* a` on the levels `0, …, L`. -/
def drivenHamiltonian (f : ℕ → ℝ) (F : ℂ) (L : ℕ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  diagonal (fun n : Fin (L + 1) => (f n : ℂ)) + F • (lowering (L + 1))ᴴ + star F • lowering (L + 1)

/-- The master equation with one-photon loss at rate `γ` on the levels `0, …, L`. -/
def truncatedGenerator (γ : ℝ) (f : ℕ → ℝ) (F : ℂ) (L : ℕ) :
    MatrixMap (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  lindbladGenerator (drivenHamiltonian f F L) fun _ : Fin 1 => ((√γ : ℝ) : ℂ) • lowering (L + 1)

/-- A matrix on the levels `0, …, L`, continued by zero to the whole ladder. -/
def extendByZero {L : ℕ} (ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) : Matrix ℕ ℕ ℂ := fun m n =>
  if h : m < L + 1 ∧ n < L + 1 then ρ ⟨m, h.1⟩ ⟨n, h.2⟩ else 0

variable {L : ℕ}

/-- The Hamiltonian is Hermitian for every complex drive. -/
theorem drivenHamiltonian_isHermitian (f : ℕ → ℝ) (F : ℂ) (L : ℕ) :
    (drivenHamiltonian f F L).IsHermitian := by
  have h : (diagonal (fun n : Fin (L + 1) => (f n : ℂ)))ᴴ =
      diagonal (fun n : Fin (L + 1) => (f n : ℂ)) := by
    rw [diagonal_conjTranspose]
    congr 1
  rw [IsHermitian, drivenHamiltonian, conjTranspose_add, conjTranspose_add, conjTranspose_smul,
    conjTranspose_smul, conjTranspose_conjTranspose, star_star, h, add_right_comm]

private theorem extend_val (ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) (i j : Fin (L + 1)) :
    extendByZero ρ i j = ρ i j := dite_eq_left ⟨i.2, j.2⟩

private theorem extend_left (ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) {m : ℕ} (hm : ¬m < L + 1)
    (n : ℕ) : extendByZero ρ m n = 0 := dite_eq_right fun h => hm h.1

private theorem extend_right (ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) {n : ℕ} (hn : ¬n < L + 1)
    (m : ℕ) : extendByZero ρ m n = 0 := dite_eq_right fun h => hn h.2

private theorem lowering_mul_apply (X : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (i j : Fin (L + 1)) :
    (lowering (L + 1) * X) i j = (√((i : ℝ) + 1) : ℝ) * extendByZero X (i + 1) j := by
  rw [Matrix.mul_apply]
  by_cases h : (i : ℕ) + 1 < L + 1
  · rw [Finset.sum_eq_single (⟨i + 1, h⟩ : Fin (L + 1))]
    · rw [← extend_val X ⟨i + 1, h⟩ j]
      simp [lowering]
    · intro k _ hk
      have : ¬(k : ℕ) = i + 1 := fun h' => hk (Fin.ext h')
      simp [lowering, this]
    · simp
  · rw [extend_left X h, mul_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : ¬(k : ℕ) = i + 1 := fun h' => h (h' ▸ k.2)
    simp [lowering, this]

private theorem raising_mul_apply (X : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (i j : Fin (L + 1)) :
    ((lowering (L + 1))ᴴ * X) i j = (√(i : ℝ) : ℝ) * extendByZero X (i - 1) j := by
  rw [Matrix.mul_apply]
  by_cases h : (i : ℕ) = 0
  · simp only [h, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [lowering, h]
  · have h1 : (i : ℕ) - 1 < L + 1 := by omega
    rw [Finset.sum_eq_single (⟨i - 1, h1⟩ : Fin (L + 1))]
    · have h2 : (i : ℕ) = i - 1 + 1 := by omega
      rw [← extend_val X ⟨i - 1, h1⟩ j]
      simp [lowering, ← h2]
    · intro k _ hk
      have : ¬(i : ℕ) = k + 1 := fun h' => hk (Fin.ext (by simp only; omega))
      simp [lowering, this]
    · simp

private theorem extend_conjTranspose (X : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) (m n : ℕ) :
    extendByZero Xᴴ m n = star (extendByZero X n m) := by
  unfold extendByZero
  by_cases h : m < L + 1 ∧ n < L + 1
  · rw [dite_eq_left h, dite_eq_left h.symm]
    rfl
  · rw [dite_eq_right h, dite_eq_right fun h' => h h'.symm, star_zero]

private theorem mul_raising_apply (X : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (i j : Fin (L + 1)) :
    (X * (lowering (L + 1))ᴴ) i j = (√((j : ℝ) + 1) : ℝ) * extendByZero X i (j + 1) := by
  have h : X * (lowering (L + 1))ᴴ = (lowering (L + 1) * Xᴴ)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h, conjTranspose_apply, lowering_mul_apply, extend_conjTranspose, star_mul', star_star]
  simp

private theorem mul_lowering_apply (X : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (i j : Fin (L + 1)) :
    (X * lowering (L + 1)) i j = (√(j : ℝ) : ℝ) * extendByZero X i (j - 1) := by
  have h : X * lowering (L + 1) = ((lowering (L + 1))ᴴ * Xᴴ)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
  rw [h, conjTranspose_apply, raising_mul_apply, extend_conjTranspose, star_mul', star_star]
  simp

/-- The number operator is `a† a` at every cutoff. -/
theorem raising_mul_lowering (L : ℕ) :
    (lowering (L + 1))ᴴ * lowering (L + 1) = numberOp (L + 1) := by
  ext i j
  rw [raising_mul_apply, numberOp, diagonal_apply]
  by_cases h : (i : ℕ) = 0
  · simp [h]
  · have h1 : (i : ℕ) - 1 < L + 1 := by omega
    have h2 : (i : ℕ) = i - 1 + 1 := by omega
    have h3 := extend_val (lowering (L + 1)) ⟨i - 1, h1⟩ j
    simp only at h3
    rw [h3]
    by_cases hij : i = j
    · subst hij
      simp only [lowering, of_apply, ← h2, ite_true]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      simp
    · have : ¬(j : ℕ) = i - 1 + 1 := fun h' => hij (Fin.ext (by omega))
      simp [lowering, this, hij]

private theorem extend_lowering_mul (X : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (i j : Fin (L + 1)) :
    (lowering (L + 1) * X * (lowering (L + 1))ᴴ) i j =
      (√((i : ℝ) + 1) : ℝ) * (√((j : ℝ) + 1) : ℝ) * extendByZero X (i + 1) (j + 1) := by
  rw [mul_raising_apply]
  by_cases h : (j : ℕ) + 1 < L + 1
  · have h3 := extend_val (lowering (L + 1) * X) i ⟨j + 1, h⟩
    simp only at h3
    rw [h3, lowering_mul_apply]
    ring
  · rw [extend_right _ h, extend_right _ h]
    ring

/-- On the levels `0, …, L` the cut-off master equation has the matrix elements of the full one
for the state continued by zero. The cutoff changes only the elements that leave these levels,
such as `⟨L + 1| ρ' |n⟩`, so the defect of the commutator `[a, a†]` at the top level does not enter
the equations for the populations. -/
theorem truncatedGenerator_apply (hγ : 0 ≤ γ) (ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (i j : Fin (L + 1)) :
    truncatedGenerator γ f F L ρ i j = arrayGenerator γ f F (extendByZero ρ) i j := by
  have hs : ((√γ : ℝ) : ℂ) * ((√γ : ℝ) : ℂ) = γ := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ]
  have hN : (((√γ : ℝ) : ℂ) • lowering (L + 1))ᴴ * (((√γ : ℝ) : ℂ) • lowering (L + 1)) =
      (γ : ℂ) • numberOp (L + 1) := by
    rw [conjTranspose_smul, smul_mul_smul_comm, raising_mul_lowering, Complex.star_def,
      Complex.conj_ofReal, hs]
  have hJ : ((√γ : ℝ) : ℂ) • lowering (L + 1) * ρ * (((√γ : ℝ) : ℂ) • lowering (L + 1))ᴴ =
      (γ : ℂ) • (lowering (L + 1) * ρ * (lowering (L + 1))ᴴ) := by
    rw [conjTranspose_smul, smul_mul_assoc, smul_mul_smul_comm, Complex.star_def,
      Complex.conj_ofReal, hs]
  rw [truncatedGenerator, lindbladGenerator, LinearMap.add_apply, LinearMap.add_apply,
    lindbladHamPart_apply, lindbladJump_apply, lindbladAnticommPart_apply, Fin.sum_univ_one,
    Fin.sum_univ_one, hN, hJ, drivenHamiltonian]
  have e := extend_lowering_mul ρ i j
  generalize lowering (L + 1) * ρ * (lowering (L + 1))ᴴ = J at e
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, diagonal_mul, mul_diagonal, numberOp,
    lowering_mul_apply, raising_mul_apply, mul_raising_apply, mul_lowering_apply, arrayGenerator,
    extend_val, e]
  ring

private theorem nearPositive_extend {ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    (hρ : ρ.PosSemidef) : NearPositive (extendByZero ρ) := by
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩
  · rw [← extend_conjTranspose, hρ.1]
  · by_cases h : n < L + 1
    · rw [show extendByZero ρ n n = ρ ⟨n, h⟩ ⟨n, h⟩ from extend_val ρ ⟨n, h⟩ ⟨n, h⟩]
      exact diag_re_nonneg hρ _
    · rw [extend_left ρ h, Complex.zero_re]
  · by_cases h : n + 1 < L + 1
    · have h' : n < L + 1 := by omega
      rw [show extendByZero ρ n (n + 1) = ρ ⟨n, h'⟩ ⟨n + 1, h⟩ from extend_val ρ ⟨n, h'⟩ ⟨n + 1, h⟩,
        show extendByZero ρ n n = ρ ⟨n, h'⟩ ⟨n, h'⟩ from extend_val ρ ⟨n, h'⟩ ⟨n, h'⟩,
        show extendByZero ρ (n + 1) (n + 1) = ρ ⟨n + 1, h⟩ ⟨n + 1, h⟩ from
          extend_val ρ ⟨n + 1, h⟩ ⟨n + 1, h⟩]
      exact minor_le hρ _ _
    · rw [extend_right ρ h, extend_right ρ h]
      simp

private theorem hasSum_extend (ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) (g : ℕ → ℝ) :
    HasSum (fun n => g n * (extendByZero ρ n n).re) (∑ i : Fin (L + 1), g i * (ρ i i).re) := by
  have h : ∑ i : Fin (L + 1), g i * (ρ i i).re =
      ∑ n ∈ Finset.range (L + 1), g n * (extendByZero ρ n n).re := by
    rw [← Fin.sum_univ_eq_sum_range (fun n => g n * (extendByZero ρ n n).re) (L + 1)]
    exact Finset.sum_congr rfl fun i _ => by rw [extend_val]
  rw [h]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  rw [extend_left ρ (by simpa using hn), Complex.zero_re, mul_zero]

private theorem extend_stationary (hγ : 0 ≤ γ) {ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    (h : truncatedGenerator γ f F L ρ = 0) (n : ℕ) :
    (arrayGenerator γ f F (extendByZero ρ) n n).re = 0 := by
  by_cases hn : n < L + 1
  · have := truncatedGenerator_apply (f := f) (F := F) hγ ρ ⟨n, hn⟩ ⟨n, hn⟩
    rw [h] at this
    simp only [Matrix.zero_apply] at this
    rw [← this, Complex.zero_re]
  · have h1 : ¬n + 1 < L + 1 := by omega
    simp only [arrayGenerator, extend_left ρ hn, extend_right ρ hn, extend_left ρ h1]
    simp

/-- **Poisson domination at a finite cutoff.** In every stationary density matrix of the model on
the levels `0, …, L`, the mean of a nondecreasing function of the occupation is at most its
Poisson mean. The right side does not depend on `L` or `f`. -/
theorem truncated_sum_le_poisson (hγ : 0 < γ) {ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    (hρ : IsDensityOperator ρ) (h : truncatedGenerator γ f F L ρ = 0) {g : ℕ → ℝ}
    (hg : Monotone g) (hs : Summable fun n => g n * poissonWeight (pumpScale γ F) n) :
    ∑ i : Fin (L + 1), g i * (ρ i i).re ≤ ∑' n, g n * poissonWeight (pumpScale γ F) n := by
  have hN := nearPositive_extend hρ.1
  have h1 : HasSum (fun n => (extendByZero ρ n n).re) 1 := by
    have := hasSum_extend ρ fun _ => 1
    simp only [one_mul] at this
    rwa [← Complex.re_sum, show ∑ i, ρ i i = 1 from hρ.2, Complex.one_re] at this
  rw [← (hasSum_extend ρ g).tsum_eq]
  exact (tsum_le_poisson (pumpScale_nonneg γ F) hN.nonneg h1
    (core_succ_le hγ hN (extend_stationary hγ.le h)) hg hs).2

/-- **Mean occupation at a finite cutoff**: `Tr (N ρ) ≤ (2 |F| / γ)²` in every stationary density
matrix, for every cutoff and every `f`. -/
theorem truncated_occupation_le (hγ : 0 < γ) {ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    (hρ : IsDensityOperator ρ) (h : truncatedGenerator γ f F L ρ = 0) :
    (numberOp (L + 1) * ρ).trace.re ≤ (2 * ‖F‖ / γ) ^ 2 := by
  have hq := hasSum_descFactorial_poisson (pumpScale γ F) 1
  have := truncated_sum_le_poisson hγ hρ h (descFactorial_mono 1) hq.summable
  rw [hq.tsum_eq, pow_one] at this
  simpa [numberOp, Matrix.trace, diagonal_mul, pumpScale] using this

/-- **Tail at a finite cutoff**: `P(N ≥ m) ≤ e^{-R} (e R / m)^m` for `m ≥ R = (2 |F| / γ)²`, in
every stationary density matrix and uniformly in the cutoff. -/
theorem truncated_tail_le (hγ : 0 < γ) {ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    (hρ : IsDensityOperator ρ) (h : truncatedGenerator γ f F L ρ = 0) {m : ℕ}
    (hm : pumpScale γ F ≤ m) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (L + 1) => m ≤ (i : ℕ)), (ρ i i).re ≤
      Real.exp (-pumpScale γ F) * (Real.exp 1 * pumpScale γ F / m) ^ m := by
  have hN := nearPositive_extend hρ.1
  have h1 : HasSum (fun n => (extendByZero ρ n n).re) 1 := by
    have := hasSum_extend ρ fun _ => 1
    simp only [one_mul] at this
    rwa [← Complex.re_sum, show ∑ i, ρ i i = 1 from hρ.2, Complex.one_re] at this
  have := core_tail (pumpScale_nonneg γ F) hN.nonneg h1
    (core_succ_le hγ hN (extend_stationary hγ.le h)) hm
  rw [(hasSum_extend ρ fun n => if m ≤ n then 1 else 0).tsum_eq] at this
  simpa [Finset.sum_filter, ite_mul] using this

/-! ## The equation for the mean occupation -/

private theorem sum_mul_diff (J d : ℕ → ℝ) (h : ∀ n, d (n + 1) = J n - J (n + 1)) (K : ℕ) :
    ∑ n ∈ Finset.range (K + 1), (n : ℝ) * d n = ∑ n ∈ Finset.range K, J n - K * J K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, h]
    push_cast
    ring

private theorem trace_mul_raising (ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) :
    (ρ * (lowering (L + 1))ᴴ).trace =
      ∑ n ∈ Finset.range (L + 1), (√((n : ℝ) + 1) : ℝ) * extendByZero ρ n (n + 1) := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun n => ((√((n : ℝ) + 1) : ℝ) : ℂ) * extendByZero ρ n (n + 1)) (L + 1)]
  exact Finset.sum_congr rfl fun i _ => mul_raising_apply ρ i i

private theorem trace_numberOp_mul (ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) :
    (numberOp (L + 1) * ρ).trace.re =
      ∑ n ∈ Finset.range (L + 1), ((n : ℝ) + 1) * (extendByZero ρ (n + 1) (n + 1)).re := by
  have h0 : extendByZero ρ (L + 1) (L + 1) = 0 := extend_left ρ (by simp) _
  have h : (numberOp (L + 1) * ρ).trace.re =
      ∑ n ∈ Finset.range (L + 1), (n : ℝ) * (extendByZero ρ n n).re := by
    rw [← Fin.sum_univ_eq_sum_range (fun n => (n : ℝ) * (extendByZero ρ n n).re) (L + 1),
      Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [extend_val, diag_apply, numberOp, diagonal_mul, ← Complex.ofReal_natCast,
      Complex.re_ofReal_mul]
  rw [h, Finset.sum_range_succ', Finset.sum_range_succ, h0]
  simp

/-- **Equation of motion of the mean occupation**: `d⟨N⟩/dt = -γ ⟨N⟩ + 2 Im (F ⟨a†⟩)` for every
Hermitian matrix, with no term from the cutoff or from `f`. -/
theorem trace_numberOp_generator (hγ : 0 ≤ γ) {ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    (hρ : ρ.IsHermitian) :
    (numberOp (L + 1) * truncatedGenerator γ f F L ρ).trace.re =
      -γ * (numberOp (L + 1) * ρ).trace.re + 2 * (F * (ρ * (lowering (L + 1))ᴴ).trace).im := by
  have hh (n : ℕ) : extendByZero ρ (n + 1) n = star (extendByZero ρ n (n + 1)) := by
    rw [← extend_conjTranspose, hρ]
  have hL : numberFlux γ F (extendByZero ρ) L = 0 := by
    simp [numberFlux, extend_right ρ (show ¬L + 1 < L + 1 by omega)]
  have h1 : (numberOp (L + 1) * truncatedGenerator γ f F L ρ).trace.re =
      ∑ n ∈ Finset.range (L + 1), (n : ℝ) *
        (arrayGenerator γ f F (extendByZero ρ) n n).re := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun n => (n : ℝ) * (arrayGenerator γ f F (extendByZero ρ) n n).re) (L + 1),
      Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← truncatedGenerator_apply hγ, diag_apply, numberOp, diagonal_mul,
      ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  have h2 : ∑ n ∈ Finset.range L, numberFlux γ F (extendByZero ρ) n =
      ∑ n ∈ Finset.range (L + 1), numberFlux γ F (extendByZero ρ) n := by
    rw [Finset.sum_range_succ, hL, add_zero]
  rw [h1, sum_mul_diff _ _ (arrayGenerator_succ_re hh), hL, mul_zero, sub_zero, h2,
    trace_numberOp_mul, trace_mul_raising, Finset.mul_sum, Finset.mul_sum, Complex.im_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [numberFlux, mul_left_comm F, Complex.im_ofReal_mul]
  ring

/-- **Cauchy-Schwarz for the amplitude**: `|⟨a†⟩|² ≤ ⟨N⟩ Tr ρ` for every positive matrix. -/
theorem norm_sq_trace_raising_le {ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    (hρ : ρ.PosSemidef) :
    ‖(ρ * (lowering (L + 1))ᴴ).trace‖ ^ 2 ≤ (numberOp (L + 1) * ρ).trace.re * ρ.trace.re := by
  have hN := nearPositive_extend hρ
  have ht : ρ.trace.re = ∑ n ∈ Finset.range (L + 1), (extendByZero ρ n n).re := by
    rw [← Fin.sum_univ_eq_sum_range (fun n => (extendByZero ρ n n).re) (L + 1), Matrix.trace,
      Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [extend_val, diag_apply]
  rw [trace_mul_raising, trace_numberOp_mul, ht]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun n _ => mul_nonneg (by positivity) (hN.nonneg _)) (fun n _ => hN.nonneg n) fun n _ => ?_
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), mul_assoc, mul_comm (extendByZero ρ (n + 1) (n + 1)).re]
  exact mul_le_mul_of_nonneg_left (hN.minor n) (by positivity)

/-- In every state `d⟨N⟩/dt ≤ -γ ⟨N⟩ + 2 |F| √⟨N⟩`. -/
theorem trace_numberOp_generator_le (hγ : 0 ≤ γ) {ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    (hρ : IsDensityOperator ρ) :
    (numberOp (L + 1) * truncatedGenerator γ f F L ρ).trace.re ≤
      -γ * (numberOp (L + 1) * ρ).trace.re + 2 * ‖F‖ * √(numberOp (L + 1) * ρ).trace.re := by
  rw [trace_numberOp_generator hγ hρ.1.1]
  have h := norm_sq_trace_raising_le hρ.1
  rw [hρ.2, Complex.one_re, mul_one] at h
  have h1 : (F * (ρ * (lowering (L + 1))ᴴ).trace).im ≤
      ‖F‖ * ‖(ρ * (lowering (L + 1))ᴴ).trace‖ := by
    rw [← norm_mul]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have h2 := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h) (norm_nonneg F)
  linarith

/-! ## Existence of a stationary state -/

section Existence

open scoped Matrix.Norms.Operator

variable {d κ : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype κ]

/-- The propagator of a Lindblad generator maps states to states. -/
theorem isDensityOperator_propagator {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (K : κ → Matrix d d ℂ) {t : ℝ} (ht : 0 ≤ t) {ρ : Matrix d d ℂ} (hρ : IsDensityOperator ρ) :
    IsDensityOperator (lindbladPropagatorAction H K t ρ) := by
  refine ⟨?_, (trace_lindbladPropagatorAction H K t ρ).trans hρ.2⟩
  obtain ⟨V, hV⟩ := (isCompletelyPositive_lindbladPropagatorAction H hH K ht).exists_kraus
  rw [hV]
  simp only [MatrixMap.of_kraus, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact posSemidef_sum _ fun k _ => hρ.1.mul_mul_conjTranspose_same (V k)

/-- A linear map of states has a fixed state, by averaging over its powers. -/
private theorem exists_fixed_state (T : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ)
    (hT : ∀ ρ, IsDensityOperator ρ → IsDensityOperator (T ρ)) :
    ∃ ρ, IsDensityOperator ρ ∧ T ρ = ρ := by
  obtain ⟨ρ₀, h₀⟩ : ∃ ρ : Matrix d d ℂ, IsDensityOperator ρ :=
    ⟨_, isDensityOperator_maximallyMixed⟩
  have hK := isCompact_isDensityOperator (ι := d)
  let x (k : ℕ) : Matrix d d ℂ := (T^[k]) ρ₀
  have hx (k : ℕ) : IsDensityOperator (x k) := by
    induction k with
    | zero => exact h₀
    | succ k ih =>
      simp only [x, Function.iterate_succ_apply']
      exact hT _ ih
  let s (n : ℕ) : Matrix d d ℂ := ((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), x k
  have hs (n : ℕ) : IsDensityOperator (s n) := by
    constructor
    · exact (posSemidef_sum _ fun k _ => (hx k).1).smul (by positivity)
    · simp only [s, trace_smul, trace_sum, (hx _).2, Finset.sum_const, Finset.card_range]
      rw [Complex.real_smul]
      push_cast
      simp only [nsmul_eq_mul, mul_one]
      push_cast
      exact inv_mul_cancel₀ (by exact_mod_cast n.succ_ne_zero)
  have hTs (n : ℕ) : T (s n) - s n = ((n : ℝ) + 1)⁻¹ • (x (n + 1) - x 0) := by
    have h1 : T (s n) = ((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), x (k + 1) := by
      simp only [s, LinearMap.map_smul_of_tower, map_sum, x, Function.iterate_succ_apply']
    rw [h1, ← smul_sub, ← Finset.sum_sub_distrib, Finset.sum_range_sub]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun ρ => ρ) continuousOn_id
  have : FirstCountableTopology (Matrix d d ℂ) :=
    inferInstanceAs (FirstCountableTopology (d → d → ℂ))
  obtain ⟨ρ, hρ, φ, hφ, hlim⟩ := hK.tendsto_subseq hs
  refine ⟨ρ, hρ, sub_eq_zero.1 ?_⟩
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  have h1 : Tendsto (fun n => T (s (φ n)) - s (φ n)) atTop (𝓝 (T ρ - ρ)) :=
    ((hTc.tendsto ρ).comp hlim).sub hlim
  have h2 : Tendsto (fun n => T (s n) - s n) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (C + C)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (C + C)
    refine squeeze_zero_norm (fun n => ?_) h3
    rw [hTs, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hC _ (hx _)) (hC _ (hx _)))) (by positivity)
  exact tendsto_nhds_unique h1 (h2.comp hφ.tendsto_atTop)

omit [Nonempty d] in
/-- The propagator solves the master equation. -/
theorem hasDerivAt_propagator (H : Matrix d d ℂ) (K : κ → Matrix d d ℂ) (ρ : Matrix d d ℂ)
    (t : ℝ) :
    HasDerivAt (fun t => lindbladPropagatorAction H K t ρ)
      (lindbladGenerator H K (lindbladPropagatorAction H K t ρ)) t := by
  let b := Matrix.stdBasis ℂ d d
  let φ : Matrix (d × d) (d × d) ℂ →ₗ[ℂ] Matrix d d ℂ :=
    (LinearMap.applyₗ ρ) ∘ₗ (Matrix.toLin b b).toLinearMap
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (lindbladLiouvillian H K) t
  have h2 := (φ.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
  have h3 : φ (lindbladLiouvillian H K * NormedSpace.exp (t • lindbladLiouvillian H K)) =
      lindbladGenerator H K (lindbladPropagatorAction H K t ρ) := by
    change Matrix.toLin b b _ ρ = _
    rw [Matrix.toLin_mul b b b, lindbladLiouvillian, Matrix.toLin_toMatrix]
    rfl
  exact h3 ▸ h2

/-- **Existence of a stationary state** of a Lindblad equation in finite dimension, for every
Hermitian Hamiltonian and every finite family of jump operators. The propagators at the times
`2⁻ᵏ` have fixed states by averaging, these sets of fixed states decrease, and a common fixed
state is stationary. Uniqueness is not claimed. -/
theorem exists_stationary_state {H : Matrix d d ℂ} (hH : H.IsHermitian) (K : κ → Matrix d d ℂ) :
    ∃ ρ, IsDensityOperator ρ ∧ lindbladGenerator H K ρ = 0 := by
  let Λ (t : ℝ) := lindbladPropagatorAction H K t
  let S (k : ℕ) : Set (Matrix d d ℂ) := {ρ | IsDensityOperator ρ ∧ Λ ((1 / 2) ^ k) ρ = ρ}
  have hcl (k : ℕ) : IsClosed (S k) := isClosed_isDensityOperator.inter
    (isClosed_eq (Λ _).continuous_of_finiteDimensional continuous_id)
  have hdec (k : ℕ) : S (k + 1) ⊆ S k := by
    rintro ρ ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have h3 : Λ ((1 / 2) ^ k) = Λ ((1 / 2) ^ (k + 1)) ∘ₗ Λ ((1 / 2) ^ (k + 1)) := by
      simp only [Λ, lindbladPropagatorAction]
      rw [← Matrix.toLin_mul, lindblad_semigroup]
      congr 2
      ring
    rw [h3, LinearMap.comp_apply, h2, h2]
  obtain ⟨ρ, hρ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hdec
    (fun k => exists_fixed_state _ fun ρ hρ => isDensityOperator_propagator hH K (by positivity) hρ)
    (isCompact_isDensityOperator.of_isClosed_subset (hcl 0) fun _ h => h.1) hcl
  rw [Set.mem_iInter] at hρ
  refine ⟨ρ, (hρ 0).1, ?_⟩
  have h0 : Λ 0 ρ = ρ := by
    simp only [Λ, lindbladPropagatorAction]
    rw [lindblad_propagator_zero, Matrix.toLin_one, LinearMap.id_apply]
  have hd := hasDerivAt_propagator H K ρ 0
  change HasDerivAt _ (lindbladGenerator H K (Λ 0 ρ)) 0 at hd
  rw [h0] at hd
  have hd' : Tendsto (slope (fun t => Λ t ρ) 0) (𝓝[≠] 0) (𝓝 (lindbladGenerator H K ρ)) :=
    hasDerivAt_iff_tendsto_slope.1 hd
  have hseq : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall fun k => by simp⟩
  refine tendsto_nhds_unique (hd'.comp hseq) (tendsto_const_nhds.congr fun k => ?_)
  have h1 : Λ ((1 / 2) ^ k) ρ = ρ := (hρ k).2
  simp only [Function.comp, slope, vsub_eq_sub]
  change 0 = _ • (Λ ((1 / 2) ^ k) ρ - Λ 0 ρ)
  rw [h1, h0, sub_self, smul_zero]

end Existence

/-- **The cut-off model has a stationary state**, for every level function `f`, drive and cutoff. -/
theorem exists_truncated_stationary (γ : ℝ) (f : ℕ → ℝ) (F : ℂ) (L : ℕ) :
    ∃ ρ, IsDensityOperator ρ ∧ truncatedGenerator γ f F L ρ = 0 :=
  exists_stationary_state (drivenHamiltonian_isHermitian f F L) _

/-- **A driven stationary state is not the vacuum**: for `F ≠ 0` and at least two levels its mean
occupation is positive. -/
theorem truncated_occupation_pos (hγ : 0 ≤ γ) (hF : F ≠ 0) (hL : 1 ≤ L)
    {ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ} (hρ : IsDensityOperator ρ)
    (h : truncatedGenerator γ f F L ρ = 0) : 0 < (numberOp (L + 1) * ρ).trace.re := by
  have hN := nearPositive_extend hρ.1
  have h0 (n : ℕ) : 0 ≤ ((n : ℝ) + 1) * (extendByZero ρ (n + 1) (n + 1)).re :=
    mul_nonneg (by positivity) (hN.nonneg _)
  rw [trace_numberOp_mul]
  refine (Finset.sum_nonneg fun n _ => h0 n).lt_of_ne' fun hz => hF ?_
  have hp (i : Fin (L + 1)) (hi : 1 ≤ (i : ℕ)) : (ρ i i).re = 0 := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun n _ => h0 n).1 hz (i - 1)
      (Finset.mem_range.2 (by omega))
    have h2 : (i : ℕ) - 1 + 1 = i := by omega
    rw [h2, extend_val] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by positivity)
  have hl (i : Fin (L + 1)) (hi : 1 ≤ (i : ℕ)) (j : Fin (L + 1)) : ρ i j = 0 := by
    have h1 := minor_le hρ.1 i j
    rw [hp i hi, zero_mul] at h1
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (h1.antisymm (sq_nonneg _)))
  have hr (i : Fin (L + 1)) (hi : 1 ≤ (i : ℕ)) (j : Fin (L + 1)) : ρ j i = 0 := by
    rw [← hρ.1.1.apply j i, hl i hi j, star_zero]
  have he {m n : ℕ} (hm : 1 ≤ m ∨ 1 ≤ n) : extendByZero ρ m n = 0 := by
    unfold extendByZero
    split_ifs with hmn
    · rcases hm with hm | hm
      · exact hl _ hm _
      · exact hr _ hm _
    · rfl
  have h00 : extendByZero ρ 0 0 = 1 := by
    have ht : ρ.trace = ρ 0 0 := Finset.sum_eq_single _ (fun i _ hi => hl i (by
      have : (i : ℕ) ≠ 0 := fun h' => hi (Fin.ext h')
      omega) i) (by simp)
    rw [hρ.2] at ht
    exact ((extend_val ρ 0 0).trans ht.symm)
  have hg := truncatedGenerator_apply (f := f) (F := F) hγ ρ ⟨1, by omega⟩ ⟨0, by omega⟩
  rw [h] at hg
  simp only [Matrix.zero_apply, arrayGenerator, he (Or.inl le_rfl),
    he (Or.inl (show 1 ≤ 1 + 1 by omega)), h00, Nat.sub_self] at hg
  simpa using hg

/-! ## Removal of the cutoff -/

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem exists_factor {d : Type*} [Fintype d] [DecidableEq d] {ρ : Matrix d d ℂ}
    (hρ : ρ.PosSemidef) : ∃ B : Matrix d d ℂ, ρ = Bᴴ * B :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hρ.nonneg

private theorem posSemidef_extend {ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    (hρ : ρ.PosSemidef) : (extendByZero ρ).PosSemidef := by
  obtain ⟨B, rfl⟩ := exists_factor hρ
  let b (k : Fin (L + 1)) (m : ℕ) : ℂ := if h : m < L + 1 then B k ⟨m, h⟩ else 0
  have h : extendByZero (Bᴴ * B) = ∑ k, vecMulVec (star (b k)) (b k) := by
    ext m n
    rw [Matrix.sum_apply]
    simp only [vecMulVec_apply, Pi.star_apply]
    by_cases hm : m < L + 1
    · by_cases hn : n < L + 1
      · rw [show extendByZero (Bᴴ * B) m n = (Bᴴ * B) ⟨m, hm⟩ ⟨n, hn⟩ from
          extend_val _ ⟨m, hm⟩ ⟨n, hn⟩, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [b, dite_eq_left hm, dite_eq_left hn, conjTranspose_apply]
      · rw [extend_right _ hn]
        simp only [b, dite_eq_right hn, mul_zero, Finset.sum_const_zero]
    · rw [extend_left _ hm]
      simp only [b, dite_eq_right hm, star_zero, zero_mul, Finset.sum_const_zero]
  rw [h]
  exact posSemidef_sum _ fun k _ => posSemidef_vecMulVec_star_self (b k)

/-- **Existence of a stationary state on the whole number ladder**, for every level function `f`,
in particular for every detuning and Kerr coefficient. It is a limit of the cut-off stationary
states along a subsequence. The uniform bound on the mean occupation keeps the trace equal to
one in the limit. -/
theorem exists_stationary_densityArray (hγ : 0 < γ) (f : ℕ → ℝ) (F : ℂ) :
    ∃ ρ, IsDensityArray ρ ∧ arrayGenerator γ f F ρ = 0 := by
  choose σ hσ hstat using exists_truncated_stationary γ f F
  let X (L : ℕ) : ℕ → ℕ → ℂ := extendByZero (σ L)
  have hN (L : ℕ) : NearPositive (X L) := nearPositive_extend (hσ L).1
  have hsum (L : ℕ) : HasSum (fun n => (X L n n).re) 1 := by
    have := hasSum_extend (σ L) fun _ => 1
    simp only [one_mul] at this
    rwa [← Complex.re_sum, show ∑ i, σ L i i = 1 from (hσ L).2, Complex.one_re] at this
  have hle (L n : ℕ) : (X L n n).re ≤ 1 := le_hasSum (hsum L) n fun j _ => (hN L).nonneg j
  have hbd (L m n : ℕ) : ‖X L m n‖ ≤ 1 := by
    have h1 := minor_le (posSemidef_extend (hσ L).1) m n
    have h2 := mul_le_mul (hle L m) (hle L n) ((hN L).nonneg n) zero_le_one
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 (h1.trans (h2.trans_eq (one_mul 1)))
  have hK : IsCompact (Set.univ.pi fun _ : ℕ => Set.univ.pi fun _ : ℕ =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨ρ, -, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := X) fun L => by
    intro m _ n _
    simpa using hbd L m n
  have ht (m n : ℕ) : Tendsto (fun k => X (φ k) m n) atTop (𝓝 (ρ m n)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim m) n
  have htr (n : ℕ) : Tendsto (fun k => (X (φ k) n n).re) atTop (𝓝 (ρ n n).re) :=
    (Complex.continuous_re.tendsto _).comp (ht n n)
  have hpos (n : ℕ) : 0 ≤ (ρ n n).re := ge_of_tendsto' (htr n) fun k => (hN _).nonneg n
  have hpartial (m : ℕ) : Tendsto (fun k => ∑ n ∈ Finset.range m, (X (φ k) n n).re) atTop
      (𝓝 (∑ n ∈ Finset.range m, (ρ n n).re)) := tendsto_finsetSum _ fun n _ => htr n
  have hup (m : ℕ) : ∑ n ∈ Finset.range m, (ρ n n).re ≤ 1 :=
    le_of_tendsto' (hpartial m) fun k => sum_le_hasSum _ (fun n _ => (hN _).nonneg n) (hsum _)
  have hlow (m : ℕ) : (m : ℝ) * (1 - ∑ n ∈ Finset.range m, (ρ n n).re) ≤ pumpScale γ F := by
    refine le_of_tendsto' ((tendsto_const_nhds.sub (hpartial m)).const_mul _) fun k => ?_
    have h1 : ∑ i : Fin (φ k + 1), (i : ℝ) * (σ (φ k) i i).re ≤ pumpScale γ F := by
      have := truncated_occupation_le hγ (hσ (φ k)) (hstat (φ k))
      simpa [numberOp, Matrix.trace, diagonal_mul, pumpScale] using this
    have h2 := hasSum_extend (σ (φ k)) fun n => (n : ℝ)
    have h3 : HasSum (fun n => if n ∈ Finset.range m then (X (φ k) n n).re else 0)
        (∑ n ∈ Finset.range m, (X (φ k) n n).re) := by
      have h4 : ∑ n ∈ Finset.range m, (X (φ k) n n).re =
          ∑ n ∈ Finset.range m, if n ∈ Finset.range m then (X (φ k) n n).re else 0 :=
        Finset.sum_congr rfl fun n hn => (ite_eq_left hn).symm
      rw [h4]
      exact hasSum_sum_of_ne_finset_zero fun n hn => ite_eq_right hn
    refine (hasSum_le (fun n => ?_) (((hsum (φ k)).sub h3).mul_left (m : ℝ)) h2).trans h1
    have hp := (hN (φ k)).nonneg n
    change (m : ℝ) * ((X (φ k) n n).re - _) ≤ n * (X (φ k) n n).re
    split_ifs with hn
    · rw [sub_self, mul_zero]
      positivity
    · rw [sub_zero]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by simpa using hn)) hp
  have hpsd : Matrix.PosSemidef (ρ : Matrix ℕ ℕ ℂ) := by
    have hP (k : ℕ) := posSemidef_extend (hσ (φ k)).1
    refine ⟨?_, fun x => ?_⟩
    · ext m n
      refine tendsto_nhds_unique ((continuous_star.tendsto _).comp (ht n m)) ((ht m n).congr ?_)
      exact fun k => ((hP k).1.apply m n).symm
    · refine isClosed_complex_nonneg.mem_of_tendsto (f := fun k => x.sum fun i xi =>
        x.sum fun j xj => star xi * X (φ k) i j * xj) (b := atTop) ?_
        (Eventually.of_forall fun k => (hP k).2 x)
      exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        ((ht i j).const_mul _).mul_const _
  refine ⟨ρ, ⟨hpsd, ?_⟩, ?_⟩
  · refine (hasSum_iff_tendsto_nat_of_nonneg hpos 1).2 ?_
    have hinv : Tendsto (fun m : ℕ => 1 - pumpScale γ F / m) atTop (𝓝 1) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (pumpScale γ F)).const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_
      (Eventually.of_forall hup)
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    rw [sub_le_comm, le_div_iff₀ hm', mul_comm]
    exact hlow m
  · ext m n
    have h1 : Tendsto (fun k => arrayGenerator γ f F (X (φ k)) m n) atTop
        (𝓝 (arrayGenerator γ f F ρ m n)) := by
      have h := (((((ht m n).const_mul ((f m : ℂ) - f n)).add
        ((ht (m - 1) n).const_mul (F * (√(m : ℝ) : ℝ)))).add
        ((ht (m + 1) n).const_mul (star F * (√((m : ℝ) + 1) : ℝ)))).sub
        ((ht m (n + 1)).const_mul (F * (√((n : ℝ) + 1) : ℝ)))).sub
        ((ht m (n - 1)).const_mul (star F * (√(n : ℝ) : ℝ)))
      exact (h.const_mul (-Complex.I)).add ((((ht (m + 1) (n + 1)).const_mul
        ((√((m : ℝ) + 1) : ℝ) * (√((n : ℝ) + 1) : ℝ) : ℂ)).sub
          ((ht m n).const_mul (((m : ℂ) + n) / 2))).const_mul (γ : ℂ))
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (m + n)] with k hk
    have hk' := hφ.id_le k
    simp only [id] at hk'
    have h2 := truncatedGenerator_apply (f := f) (F := F) hγ.le (σ (φ k)) ⟨m, by omega⟩
      ⟨n, by omega⟩
    rw [hstat] at h2
    exact h2

/-! ## Bound at finite time -/

section Transient

open scoped Matrix.Norms.Operator

/-- **Occupation at finite time.** For every initial state of the cut-off model and constant drive,
`√⟨N⟩(t) ≤ e^{-γ t / 2} √⟨N⟩(0) + (2 |F| / γ) (1 - e^{-γ t / 2})`. From the vacuum the mean
occupation is at most `(2 |F| / γ)² (1 - e^{-γ t / 2})²`. -/
theorem sqrt_occupation_propagator_le (hγ : 0 < γ) {ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    (hρ : IsDensityOperator ρ) {t : ℝ} (ht : 0 ≤ t) :
    √(numberOp (L + 1) * lindbladPropagatorAction (drivenHamiltonian f F L)
        (fun _ : Fin 1 => ((√γ : ℝ) : ℂ) • lowering (L + 1)) t ρ).trace.re ≤
      Real.exp (-(γ / 2) * t) * √(numberOp (L + 1) * ρ).trace.re +
        2 * ‖F‖ / γ * (1 - Real.exp (-(γ / 2) * t)) := by
  let Λ (t : ℝ) := lindbladPropagatorAction (drivenHamiltonian f F L)
    (fun _ : Fin 1 => ((√γ : ℝ) : ℂ) • lowering (L + 1)) t ρ
  let y (t : ℝ) : ℝ := (numberOp (L + 1) * Λ t).trace.re
  have hΛ {s : ℝ} (hs : 0 ≤ s) : IsDensityOperator (Λ s) :=
    isDensityOperator_propagator (drivenHamiltonian_isHermitian f F L) _ hs hρ
  have hy0 {s : ℝ} (hs : 0 ≤ s) : 0 ≤ y s := by
    have hN := nearPositive_extend (hΛ hs).1
    simp only [y]
    rw [trace_numberOp_mul]
    exact Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (hN.nonneg _)
  have hy (s : ℝ) :
      HasDerivAt y (numberOp (L + 1) * truncatedGenerator γ f F L (Λ s)).trace.re s := by
    let φ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ →ₗ[ℂ] ℂ :=
      (Matrix.traceLinearMap _ ℂ ℂ) ∘ₗ LinearMap.mulLeft ℂ (numberOp (L + 1))
    exact ((Complex.reCLM.comp (φ.toContinuousLinearMap.restrictScalars ℝ)).hasFDerivAt
      ).comp_hasDerivAt s (hasDerivAt_propagator _ _ ρ s)
  have hΛ0 : Λ 0 = ρ := by
    simp only [Λ, lindbladPropagatorAction]
    rw [lindblad_propagator_zero, Matrix.toLin_one, LinearMap.id_apply]
  have key (e : ℝ) (he : 0 < e) : √(y t) ≤ Real.exp (-(γ / 2) * t) * √(y 0 + e ^ 2) +
      (2 * ‖F‖ / γ + e) * (1 - Real.exp (-(γ / 2) * t)) := by
    let c := 2 * ‖F‖ / γ + e
    let w (s : ℝ) : ℝ := Real.exp (γ / 2 * s) * (√(y s + e ^ 2) - c)
    have hpos {s : ℝ} (hs : 0 ≤ s) : 0 < y s + e ^ 2 := by
      have := hy0 hs
      positivity
    have hw {s : ℝ} (hs : 0 ≤ s) := ((((hasDerivAt_id s).const_mul (γ / 2)).exp).mul
      (((((hy s).add_const (e ^ 2)).sqrt (hpos hs).ne')).sub_const c))
    have hanti : AntitoneOn w (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s hs => (hw hs).continuousAt.continuousWithinAt)
        (fun s hs => (hw (interior_subset hs)).differentiableAt.differentiableWithinAt)
        fun s hs => ?_
      have hs0 : 0 ≤ s := interior_subset hs
      refine (hw hs0).deriv.trans_le ?_
      have h1 := trace_numberOp_generator_le (f := f) (F := F) hγ.le (hΛ hs0)
      change _ ≤ -γ * y s + 2 * ‖F‖ * √(y s) at h1
      have h2 : √(y s) ≤ √(y s + e ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      have h3 : √(y s + e ^ 2) ^ 2 = y s + e ^ 2 := Real.sq_sqrt (hpos hs0).le
      have h4 : 0 < √(y s + e ^ 2) := Real.sqrt_pos.2 (hpos hs0)
      have h5 : e ≤ √(y s + e ^ 2) := Real.le_sqrt_of_sq_le (by linarith [hy0 hs0])
      have h6 := mul_le_mul_of_nonneg_left h2 (norm_nonneg F)
      generalize (numberOp (L + 1) * truncatedGenerator γ f F L (Λ s)).trace.re = y' at *
      simp only [id, mul_one]
      generalize √(y s + e ^ 2) = S at *
      have h7 : y' / (2 * S) ≤ -(γ / 2) * S + γ / 2 * e + ‖F‖ := by
        rw [div_le_iff₀ (by positivity)]
        have h8 : γ * (e * e) ≤ γ * (e * S) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 he.le) hγ.le
        linear_combination h1 + 2 * h6 + h8 + γ * h3
      have h9 : γ / 2 * c = ‖F‖ + γ / 2 * e := by
        simp only [c]
        field_simp
      have h10 := mul_le_mul_of_nonneg_left h7 (Real.exp_pos (γ / 2 * s)).le
      linear_combination h10 - Real.exp (γ / 2 * s) * h9
    have h1 := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    simp only [w, mul_zero, Real.exp_zero, one_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(γ / 2) * t)).le
    rw [← mul_assoc, ← Real.exp_add, show -(γ / 2) * t + γ / 2 * t = 0 by ring, Real.exp_zero,
      one_mul] at h2
    have h3 : √(y t) ≤ √(y t + e ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    change _ ≤ _ + c * _
    linear_combination h2 + h3
  have hc : Continuous fun e : ℝ => Real.exp (-(γ / 2) * t) * √(y 0 + e ^ 2) +
      (2 * ‖F‖ / γ + e) * (1 - Real.exp (-(γ / 2) * t)) := by fun_prop
  have hlim := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h := ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun e he => key e he)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
  simp only [y, hΛ0] at h
  exact h

end Transient

/-! ## Commutators with the level Hamiltonian -/

/-- Commutator with the diagonal Hamiltonian `f(N)`, in units of a rate `ν`. -/
def levelCommutator (f : ℕ → ℝ) (ν : ℝ) (L : ℕ) (X : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) :
    Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  ((ν⁻¹ : ℝ) : ℂ) • (diagonal (fun n : Fin (L + 1) => (f n : ℂ)) * X -
    X * diagonal fun n : Fin (L + 1) => (f n : ℂ))

/-- The seminorm `√⟨X† X⟩` of a state. -/
def stateSeminorm {d : Type*} [Fintype d] (ρ X : Matrix d d ℂ) : ℝ := √(ρ * (Xᴴ * X)).trace.re

/-- The levels `Δ n + U n (n - 1) / 2` of a Kerr mode. -/
def kerrLevel (Δ U : ℝ) (n : ℕ) : ℝ := Δ * n + U * n * (n - 1) / 2

/-- Matrix elements of the nested commutators: `((f i - f j) / ν)^k X i j`. -/
theorem iterate_levelCommutator_apply (ν : ℝ) (k : ℕ)
    (X : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) (i j : Fin (L + 1)) :
    ((levelCommutator f ν L)^[k] X) i j = (((f i - f j) / ν) ^ k : ℝ) * X i j := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', levelCommutator]
    simp only [Matrix.smul_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, smul_eq_mul, ih]
    push_cast
    ring

/-- **Nested commutators of `a` with a level Hamiltonian, in the seminorm of a state.** The square
of the seminorm is `⟨N ((f N - f (N - 1)) / ν)^(2k)⟩`. -/
theorem stateSeminorm_sq_commutator {ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    (hρ : ρ.PosSemidef) (f : ℕ → ℝ) (ν : ℝ) (k : ℕ) :
    stateSeminorm ρ ((levelCommutator f ν L)^[k] (lowering (L + 1))) ^ 2 =
      ∑ i : Fin (L + 1), i * ((f i - f (i - 1)) / ν) ^ (2 * k) * (ρ i i).re := by
  have hX : ((levelCommutator f ν L)^[k] (lowering (L + 1)))ᴴ *
      (levelCommutator f ν L)^[k] (lowering (L + 1)) =
      diagonal fun i : Fin (L + 1) =>
        ((i * ((f i - f (i - 1)) / ν) ^ (2 * k) : ℝ) : ℂ) := by
    ext i j
    rw [Matrix.mul_apply, diagonal_apply]
    simp only [conjTranspose_apply, iterate_levelCommutator_apply]
    by_cases hi : (i : ℕ) = 0
    · have hz : ∀ l, lowering (L + 1) l i = 0 := fun l => by simp [lowering, hi]
      simp [hz, hi]
    · have h1 : (i : ℕ) - 1 < L + 1 := by omega
      have h2 : (i : ℕ) = i - 1 + 1 := by omega
      rw [Finset.sum_eq_single (⟨i - 1, h1⟩ : Fin (L + 1))]
      · have ha : lowering (L + 1) ⟨i - 1, h1⟩ i = ((√(i : ℝ) : ℝ) : ℂ) := by
          simp [lowering, ← h2]
        by_cases hij : i = j
        · subst hij
          rw [ha, ite_eq_left rfl, star_mul', Complex.star_def, Complex.conj_ofReal,
            Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1
          have hs : √(i : ℝ) * √(i : ℝ) = i := Real.mul_self_sqrt (by positivity)
          have he : ((f i - f (i - 1)) / ν) ^ (2 * k) = ((f (i - 1) - f i) / ν) ^ (2 * k) := by
            rw [pow_mul, pow_mul]
            congr 1
            ring
          rw [he]
          linear_combination ((f (i - 1) - f i) / ν) ^ (2 * k) * hs
        · have hz : lowering (L + 1) ⟨i - 1, h1⟩ j = 0 := by
            have : ¬(j : ℕ) = i - 1 + 1 := fun h' => hij (Fin.ext (by omega))
            simp [lowering, this]
          rw [hz, mul_zero, mul_zero, ite_eq_right hij]
      · intro l _ hl
        have hz : lowering (L + 1) l i = 0 := by
          have : ¬(i : ℕ) = l + 1 := fun h' => hl (Fin.ext (by simp only; omega))
          simp [lowering, this]
        rw [hz, mul_zero, star_zero, zero_mul]
      · simp
  have h0 : (ρ * diagonal fun i : Fin (L + 1) =>
      ((i * ((f i - f (i - 1)) / ν) ^ (2 * k) : ℝ) : ℂ)).trace.re =
      ∑ i : Fin (L + 1), i * ((f i - f (i - 1)) / ν) ^ (2 * k) * (ρ i i).re := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply, mul_diagonal, Complex.re_mul_ofReal, mul_comm]
  rw [stateSeminorm, hX, h0, Real.sq_sqrt]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) ?_)
    (diag_re_nonneg hρ i)
  rw [pow_mul]
  positivity

/-- The constant `√(R e^{1 + R (e - 1)})` of the commutator bound. -/
def commutatorConst (R : ℝ) : ℝ := √(R * Real.exp 1 * Real.exp (R * (Real.exp 1 - 1)))

private theorem factorial_two_mul_le (k : ℕ) :
    ((2 * k).factorial : ℝ) ≤ 4 ^ k * (k.factorial : ℝ) ^ 2 := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  rw [show 2 * k - k = k by omega] at h1
  have h2 : (2 * k).choose k ≤ 4 ^ k := by
    have := Nat.choose_le_two_pow (2 * k) k
    rwa [pow_mul] at this
  rw [← h1]
  push_cast
  have h3 : (((2 * k).choose k : ℕ) : ℝ) ≤ 4 ^ k := by exact_mod_cast h2
  calc
    _ = (((2 * k).choose k : ℕ) : ℝ) * (k.factorial : ℝ) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)

/-- **Kerr commutators in a stationary state.** Let `R = (2 |F| / γ)²`. In every stationary state of
the cut-off Kerr mode, the `k`-th nested commutator of `a` with the undriven Kerr Hamiltonian, in
units of any rate `ν > 0`, has seminorm at most `C k! (2 (|Δ| + |U|) / ν)^k` with
`C = commutatorConst R`. The bound does not depend on the cutoff.

The Hamiltonian in the commutators has no drive and no loss, and the seminorm is that of the state,
not the operator norm, in which the commutators grow with the cutoff. -/
theorem kerr_commutator_seminorm_le (hγ : 0 < γ) {Δ U : ℝ}
    {ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ} (hρ : IsDensityOperator ρ)
    (h : truncatedGenerator γ (kerrLevel Δ U) F L ρ = 0) {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    stateSeminorm ρ ((levelCommutator (kerrLevel Δ U) ν L)^[k] (lowering (L + 1))) ≤
      commutatorConst (pumpScale γ F) * k.factorial * (2 * (|Δ| + |U|) / ν) ^ k := by
  have hR : 0 ≤ pumpScale γ F := pumpScale_nonneg γ F
  have hq := hasSum_mul_exp_poisson (pumpScale γ F)
  have hg : Monotone fun n : ℕ => (n : ℝ) * Real.exp n := fun a b hab => by
    have h1 : (a : ℝ) ≤ b := Nat.cast_le.2 hab
    exact mul_le_mul h1 (Real.exp_le_exp.2 h1) (Real.exp_pos _).le (by positivity)
  have hE := truncated_sum_le_poisson hγ hρ h hg hq.summable
  rw [hq.tsum_eq] at hE
  generalize pumpScale γ F = R at *
  have hC : 0 ≤ commutatorConst R := Real.sqrt_nonneg _
  have hC2 : commutatorConst R ^ 2 = R * Real.exp 1 * Real.exp (R * (Real.exp 1 - 1)) :=
    Real.sq_sqrt (by positivity)
  set b := |Δ| + |U| with hb
  have hb0 : 0 ≤ b := by positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [stateSeminorm_sq_commutator hρ.1, mul_pow, mul_pow, hC2]
  calc
    _ ≤ ∑ i : Fin (L + 1), (k.factorial : ℝ) ^ 2 * ((2 * b / ν) ^ k) ^ 2 *
          ((i : ℝ) * Real.exp i * (ρ i i).re) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hp := diag_re_nonneg hρ.1 i
      by_cases hi : (i : ℕ) = 0
      · simp [hi]
      have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
      have hc : (((i : ℕ) - 1 : ℕ) : ℝ) = i - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hi), Nat.cast_one]
      have hgap : |kerrLevel Δ U i - kerrLevel Δ U (i - 1)| ≤ b * i := by
        have : kerrLevel Δ U i - kerrLevel Δ U (i - 1) = Δ + U * (i - 1) := by
          rw [kerrLevel, kerrLevel, hc]
          ring
        rw [this]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hi1)]
        nlinarith [abs_nonneg Δ, abs_nonneg U]
      have h1 : ((kerrLevel Δ U i - kerrLevel Δ U (i - 1)) / ν) ^ (2 * k) ≤
          (b / ν * i) ^ (2 * k) := by
        rw [pow_mul, pow_mul]
        refine pow_le_pow_left₀ (sq_nonneg _) ?_ k
        rw [← sq_abs, abs_div, abs_of_pos hν]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hgap hν.le
      have h2 : ((i : ℝ)) ^ (2 * k) ≤ (2 * k).factorial * Real.exp i := by
        have := Real.pow_div_factorial_le_exp (i : ℝ) (by positivity) (2 * k)
        exact ((div_le_iff₀ (by positivity)).1 this).trans_eq (mul_comm _ _)
      have h3 : (b / ν * i) ^ (2 * k) ≤
          (k.factorial : ℝ) ^ 2 * ((2 * b / ν) ^ k) ^ 2 * Real.exp i := by
        have h4 : (b / ν) ^ (2 * k) * 4 ^ k = ((2 * b / ν) ^ k) ^ 2 := by
          rw [pow_mul, ← mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
          congr 1
          ring
        calc
          _ = (b / ν) ^ (2 * k) * (i : ℝ) ^ (2 * k) := mul_pow _ _ _
          _ ≤ (b / ν) ^ (2 * k) * (4 ^ k * (k.factorial : ℝ) ^ 2 * Real.exp i) := by
            refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_right (factorial_two_mul_le k) (Real.exp_pos _).le
          _ = (b / ν) ^ (2 * k) * 4 ^ k * ((k.factorial : ℝ) ^ 2 * Real.exp i) := by ring
          _ = _ := by rw [h4]; ring
      calc
        _ ≤ (i : ℝ) * ((k.factorial : ℝ) ^ 2 * ((2 * b / ν) ^ k) ^ 2 * Real.exp i) *
            (ρ i i).re :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)) hp
        _ = _ := by ring
    _ = (k.factorial : ℝ) ^ 2 * ((2 * b / ν) ^ k) ^ 2 *
          ∑ i : Fin (L + 1), (i : ℝ) * Real.exp i * (ρ i i).re := by rw [Finset.mul_sum]
    _ ≤ (k.factorial : ℝ) ^ 2 * ((2 * b / ν) ^ k) ^ 2 *
          (R * Real.exp 1 * Real.exp (R * (Real.exp 1 - 1))) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by ring

/-- **The growth predicate for the rescaled annihilation operator.** Let `R = (2 |F| / γ)²`. In
every stationary state of the cut-off Kerr mode the nested commutators of `a / commutatorConst R`
with the undriven Kerr Hamiltonian, in units of the rate `ν = 2 (|Δ| + |U|) / √R`, have seminorms at
most `k! √R ^ k`. This is the predicate `IsBoundedByPolaritonPumpScale` at `n_max = R`.

It is `kerr_commutator_seminorm_le` at one rate. Both the normalisation and the rate are chosen to
give the growth constant `√R`; another rate gives another `n_max`. They are not derived from a
device. -/
theorem kerr_commutator_isBounded (hγ : 0 < γ) (hF : F ≠ 0) {Δ U : ℝ} (hb : 0 < |Δ| + |U|)
    {ρ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ} (hρ : IsDensityOperator ρ)
    (h : truncatedGenerator γ (kerrLevel Δ U) F L ρ = 0) :
    DKMBootstrap.IsBoundedByPolaritonPumpScale
      (fun k => stateSeminorm ρ ((levelCommutator (kerrLevel Δ U)
        (2 * (|Δ| + |U|) / √(pumpScale γ F)) L)^[k] (lowering (L + 1))) /
          commutatorConst (pumpScale γ F)) (pumpScale γ F) := by
  have hR : 0 < pumpScale γ F := by
    have := norm_pos_iff.2 hF
    unfold pumpScale
    positivity
  have hs0 : 0 < √(pumpScale γ F) := Real.sqrt_pos.2 hR
  have hC : 0 < commutatorConst (pumpScale γ F) := Real.sqrt_pos.2 (by positivity)
  intro k
  rw [mul_one, DKMBootstrap.polaritonOperatorGrowthScale, div_le_iff₀ hC]
  refine (kerr_commutator_seminorm_le hγ hρ h (by positivity) k).trans_eq ?_
  rw [div_div_cancel₀ (by positivity)]
  ring

end

end SKEFTHawking.DrivenKerrTail
