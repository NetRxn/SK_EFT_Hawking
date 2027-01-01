import SKEFTHawking.ETH.Predicates

/-!
# When all states in an energy window have the same time average

A finite system with Hermitian Hamiltonian `H`, energy basis `V` with energies `E`, and an
observable `O` with matrix elements `O_ij`. The state at time `t` is `exp(-i H t) ψ` with `ħ = 1`.
The time average of `f` is the limit of `T⁻¹ ∫₀ᵀ f` for `T → ∞` (`HasTimeAverage`).

**Convention.** In this directory "`⟨O⟩` relaxes to `a`" means that the infinite-time average of
`⟨O⟩(t)` is `a`. It does not mean that `⟨O⟩(t)` converges for `t → ∞`: in a finite system it
oscillates for ever, unless it is constant. How far it stays from the average is a separate
statement, the bound on the variance in time.

* `hasTimeAverage_expVal`: for every spectrum the average of `⟨O⟩` exists and keeps exactly the
  terms with equal energies, `∑_{E_i = E_j} c̄_i c_j O_ij`. For a simple spectrum it is
  `∑ |c_i|² O_ii` (`hasTimeAverage_expVal_of_injective`).
* `window_iff_diagonalETH`: for a simple spectrum, the average of every unit vector supported on a
  window `S` lies within `ε` of `a` if and only if `|O_ii - a| ≤ ε` for all `i ∈ S`.
* `hasTimeAverage_variance`: if the energy gaps are also distinct, the time average of
  `|⟨O⟩(t) - average|²` is `∑_{i ≠ j} |c_i|² |c_j|² |O_ij|²`. It is at most `δ²` if `|O_ij| ≤ δ` for
  `i ≠ j` in the window (`offDiagonalVariance_le`).
* `expVal_evolve_of_commute`, `conserved_not_relaxed`: an observable that commutes with `H` has
  constant expectation values, and if two of its diagonal elements in the window differ there is no
  value to which all states in the window relax.

So the diagonal elements decide the average and the off-diagonal elements bound the fluctuations.
The results hold for any finite system, chaotic or not, and say nothing about the time after which
the average is reached. Nothing is said about the value at a fixed late time.

The argument is standard: J. M. Deutsch, Phys. Rev. A 43, 2046 (1991); M. Srednicki, Phys. Rev. E
50, 888 (1994); P. Reimann, Phys. Rev. Lett. 101, 190403 (2008). References are from memory. No
novelty is claimed.
-/

noncomputable section

namespace SKEFTHawking.ETH

open Matrix Filter Topology

/-! ## Time averages -/

/-- `L` is the infinite-time average of `f`: the limit of `T⁻¹ ∫₀ᵀ f(t) dt` for `T → ∞`. -/
def HasTimeAverage (f : ℝ → ℂ) (L : ℂ) : Prop :=
  Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 L)

/-- The time average is unique. -/
theorem HasTimeAverage.unique {f : ℝ → ℂ} {L L' : ℂ} (h : HasTimeAverage f L)
    (h' : HasTimeAverage f L') : L = L' := tendsto_nhds_unique h h'

/-- A constant is its own time average. -/
theorem hasTimeAverage_const (a : ℂ) : HasTimeAverage (fun _ => a) a := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, inv_mul_cancel_left₀ hT']

/-- **The time average of `exp(i ω t)`** is one for `ω = 0` and zero otherwise. -/
theorem hasTimeAverage_exp (ω : ℝ) :
    HasTimeAverage (fun t => Complex.exp ((ω * Complex.I) * t)) (if ω = 0 then 1 else 0) := by
  by_cases h : ω = 0
  · simpa [h] using hasTimeAverage_const 1
  · rw [ite_eq_right h]
    have hc : (ω * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 h) Complex.I_ne_zero
    have hb : ∀ T : ℝ, ‖∫ t in (0 : ℝ)..T, Complex.exp ((ω * Complex.I) * t)‖ ≤ 2 / |ω| := by
      intro T
      have h1 : ∀ s : ℝ, ‖Complex.exp ((ω * Complex.I) * s)‖ = 1 := fun s => by
        rw [show (ω * Complex.I : ℂ) * s = ((ω * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [integral_exp_mul_complex hc, norm_div, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
      rw [h1, h1]
      norm_num
    refine squeeze_zero_norm' (a := fun T : ℝ => T⁻¹ * (2 / |ω|)) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with T hT
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
      exact mul_le_mul_of_nonneg_left (hb T) (inv_nonneg.2 hT.le)
    · simpa using tendsto_inv_atTop_zero.mul_const (2 / |ω|)

/-- **The time average of a finite sum of oscillations** keeps the terms of frequency zero. -/
theorem hasTimeAverage_sum {κ : Type*} [Fintype κ] (a : κ → ℂ) (ω : κ → ℝ) :
    HasTimeAverage (fun t => ∑ k, a k * Complex.exp ((ω k * Complex.I) * t))
      (∑ k, if ω k = 0 then a k else 0) := by
  have h1 := tendsto_finsetSum Finset.univ fun k (_ : k ∈ Finset.univ) =>
    (hasTimeAverage_exp (ω k)).const_mul (a k)
  have h2 : ∑ k, a k * (if ω k = 0 then 1 else 0) = ∑ k, if ω k = 0 then a k else 0 := by
    simp
  rw [h2] at h1
  refine h1.congr fun T => ?_
  have hc : ∀ k, Continuous fun t : ℝ => a k * Complex.exp ((ω k * Complex.I) * t) :=
    fun k => by fun_prop
  rw [intervalIntegral.integral_finsetSum fun k _ => (hc k).intervalIntegrable _ _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul]
  ring

/-! ## Evolution in the energy basis -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H V : Matrix ι ι ℂ} {E : ι → ℝ}

/-- The expectation value `⟨ψ|O|ψ⟩`. -/
def expVal (O : Matrix ι ι ℂ) (ψ : ι → ℂ) : ℂ := star ψ ⬝ᵥ O *ᵥ ψ

/-- The state at time `t`, `exp(-i H t) ψ`, with `ħ = 1`. -/
def evolve (H : Matrix ι ι ℂ) (ψ : ι → ℂ) (t : ℝ) : ι → ℂ :=
  NormedSpace.exp ((-(t * Complex.I) : ℂ) • H) *ᵥ ψ

/-- The amplitude `c_i = ⟨i|ψ⟩` in the energy basis. -/
def amplitude (V : Matrix ι ι ℂ) (ψ : ι → ℂ) : ι → ℂ := Vᴴ *ᵥ ψ

omit [DecidableEq ι] in
private theorem expVal_mulVec (V O : Matrix ι ι ℂ) (d : ι → ℂ) :
    expVal O (V *ᵥ d) = ∑ i, ∑ j, star (d i) * d j * matrixElement V O i j := by
  have h : expVal O (V *ᵥ d) = star d ⬝ᵥ (Vᴴ * O * V) *ᵥ d := by
    rw [expVal, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [h]
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, matrixElement]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem evolve_eq (h : IsEnergyBasis H V E) (ψ : ι → ℂ) (t : ℝ) :
    evolve H ψ t = V *ᵥ fun i => Complex.exp (-(t * Complex.I) * E i) * amplitude V ψ i := by
  have hV : V⁻¹ = Vᴴ := Matrix.inv_eq_left_inv h.unitary
  have hU : IsUnit V := IsUnit.of_mul_eq_one Vᴴ (mul_eq_one_comm.1 h.unitary)
  have h1 : (-(t * Complex.I) : ℂ) • H =
      V * (Matrix.diagonal fun i => (-(t * Complex.I) : ℂ) * E i) * V⁻¹ := by
    rw [hV]
    nth_rewrite 1 [h.eq_conj]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  rw [evolve, h1, Matrix.exp_conj _ _ hU, Matrix.exp_diagonal, hV, ← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  funext i
  rw [mulVec_diagonal, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rfl

private theorem mulVec_amplitude (h : IsEnergyBasis H V E) (ψ : ι → ℂ) :
    V *ᵥ amplitude V ψ = ψ := by
  rw [amplitude, mulVec_mulVec, mul_eq_one_comm.1 h.unitary, one_mulVec]

/-- The amplitudes of a unit vector have `∑ |c_i|² = 1`. -/
theorem sum_norm_amplitude_sq (h : IsEnergyBasis H V E) {ψ : ι → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∑ i, ‖amplitude V ψ i‖ ^ 2 = 1 := by
  have h1 : star (amplitude V ψ) ⬝ᵥ amplitude V ψ = 1 := by
    rw [amplitude, star_mulVec, Matrix.conjTranspose_conjTranspose, ← dotProduct_mulVec,
      mulVec_mulVec, mul_eq_one_comm.1 h.unitary, one_mulVec, hψ]
  rw [dotProduct] at h1
  have h2 : ∀ i, star (amplitude V ψ) i * amplitude V ψ i = ((‖amplitude V ψ i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  simp only [h2] at h1
  exact_mod_cast h1

/-- **The expectation value in the energy basis:**
`⟨O⟩(t) = ∑_{ij} c̄_i c_j O_ij exp(i (E_i - E_j) t)`. -/
theorem expVal_evolve (h : IsEnergyBasis H V E) (O : Matrix ι ι ℂ) (ψ : ι → ℂ) (t : ℝ) :
    expVal O (evolve H ψ t) = ∑ p : ι × ι,
      star (amplitude V ψ p.1) * amplitude V ψ p.2 * matrixElement V O p.1 p.2 *
        Complex.exp ((((E p.1 - E p.2 : ℝ) : ℂ) * Complex.I) * t) := by
  rw [evolve_eq h, expVal_mulVec, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 : star (Complex.exp (-(t * Complex.I) * E i)) = Complex.exp (t * Complex.I * E i) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp
  have h2 : Complex.exp ((((E i - E j : ℝ) : ℂ) * Complex.I) * t) =
      Complex.exp (t * Complex.I * E i) * Complex.exp (-(t * Complex.I) * E j) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [star_mul', h1, h2]
  ring

/-! ## The average -/

/-- **The infinite-time average for every spectrum.** It exists, and it keeps the terms with equal
energies: `∑_{E_i = E_j} c̄_i c_j O_ij`. -/
theorem hasTimeAverage_expVal (h : IsEnergyBasis H V E) (O : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    HasTimeAverage (fun t => expVal O (evolve H ψ t))
      (∑ i, ∑ j, if E i = E j then
        star (amplitude V ψ i) * amplitude V ψ j * matrixElement V O i j else 0) := by
  have h1 := hasTimeAverage_sum (fun p : ι × ι =>
    star (amplitude V ψ p.1) * amplitude V ψ p.2 * matrixElement V O p.1 p.2)
      fun p => E p.1 - E p.2
  simp only [← expVal_evolve h, sub_eq_zero, Fintype.sum_prod_type] at h1
  exact h1

/-- The diagonal average `∑ |c_i|² O_ii` of a state. -/
def diagonalAverage (V O : Matrix ι ι ℂ) (ψ : ι → ℂ) : ℂ :=
  ∑ i, ((‖amplitude V ψ i‖ ^ 2 : ℝ) : ℂ) * matrixElement V O i i

/-- **The infinite-time average for a simple spectrum** is `∑ |c_i|² O_ii`. -/
theorem hasTimeAverage_expVal_of_injective (h : IsEnergyBasis H V E) (hE : Function.Injective E)
    (O : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    HasTimeAverage (fun t => expVal O (evolve H ψ t)) (diagonalAverage V O ψ) := by
  have h1 := hasTimeAverage_expVal h O ψ
  simp only [hE.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h1
  convert h1 using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  push_cast
  rfl

/-- The eigenvector in column `i`. -/
private theorem amplitude_col (h : IsEnergyBasis H V E) (i : ι) :
    amplitude V (V *ᵥ Pi.single i 1) = Pi.single i 1 := by
  rw [amplitude, mulVec_mulVec, h.unitary, one_mulVec]

private theorem unit_col (h : IsEnergyBasis H V E) (i : ι) :
    star (V *ᵥ (Pi.single i 1 : ι → ℂ)) ⬝ᵥ (V *ᵥ Pi.single i 1) = 1 := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h.unitary, one_mulVec]
  simp [dotProduct_single]

private theorem diagonalAverage_col (h : IsEnergyBasis H V E) (O : Matrix ι ι ℂ) (i : ι) :
    diagonalAverage V O (V *ᵥ Pi.single i 1) = matrixElement V O i i := by
  rw [diagonalAverage, amplitude_col h, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- **The window criterion.** For a simple spectrum, every unit vector supported on the window `S`
has a time average within `ε` of `a` if and only if the diagonal elements in `S` lie within `ε` of
`a`. -/
theorem window_iff_diagonalETH (h : IsEnergyBasis H V E) (hE : Function.Injective E)
    (O : Matrix ι ι ℂ) (S : Set ι) (a : ℂ) (ε : ℝ) :
    (∀ ψ : ι → ℂ, star ψ ⬝ᵥ ψ = 1 → (∀ i ∉ S, amplitude V ψ i = 0) →
      ∃ L, HasTimeAverage (fun t => expVal O (evolve H ψ t)) L ∧ ‖L - a‖ ≤ ε) ↔
      DiagonalETH V O S a ε := by
  constructor
  · intro hw i hi
    obtain ⟨L, hL, hLa⟩ := hw (V *ᵥ Pi.single i 1) (unit_col h i) fun j hj => by
      rw [amplitude_col h]
      exact Pi.single_eq_of_ne (fun hji : j = i => hj (hji ▸ hi)) _
    rwa [hL.unique (hasTimeAverage_expVal_of_injective h hE O _), diagonalAverage_col h] at hLa
  · intro hd ψ hψ hS
    refine ⟨_, hasTimeAverage_expVal_of_injective h hE O ψ, ?_⟩
    have hs := sum_norm_amplitude_sq h hψ
    have h1 : diagonalAverage V O ψ - a =
        ∑ i, ((‖amplitude V ψ i‖ ^ 2 : ℝ) : ℂ) * (matrixElement V O i i - a) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, hs]
      rw [Complex.ofReal_one, one_mul, diagonalAverage]
    rw [h1]
    calc ‖∑ i, ((‖amplitude V ψ i‖ ^ 2 : ℝ) : ℂ) * (matrixElement V O i i - a)‖
        ≤ ∑ i, ‖amplitude V ψ i‖ ^ 2 * ε := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          by_cases hi : i ∈ S
          · exact mul_le_mul_of_nonneg_left (hd i hi) (sq_nonneg _)
          · simp [hS i hi]
      _ = ε := by rw [← Finset.sum_mul, hs, one_mul]

/-! ## The fluctuations -/

/-- **Distinct energy gaps:** two equal differences `E_i - E_j = E_k - E_l` with `i ≠ j` come from
the same pair. -/
def DistinctGaps (E : ι → ℝ) : Prop :=
  ∀ i j k l, i ≠ j → E i - E j = E k - E l → i = k ∧ j = l

omit [Fintype ι] [DecidableEq ι] in
/-- Distinct gaps imply a simple spectrum. -/
theorem DistinctGaps.injective {E : ι → ℝ} (h : DistinctGaps E) : Function.Injective E := by
  intro i j hij
  by_contra hne
  obtain ⟨-, h2⟩ := h i j i i hne (by rw [hij])
  exact hne h2.symm

/-- The off-diagonal sum `∑_{i ≠ j} |c_i|² |c_j|² |O_ij|²`. -/
def offDiagonalVariance (V O : Matrix ι ι ℂ) (ψ : ι → ℂ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else
    ‖amplitude V ψ i‖ ^ 2 * ‖amplitude V ψ j‖ ^ 2 * ‖matrixElement V O i j‖ ^ 2

/-- **The fluctuations in time.** For distinct gaps the time average of `|⟨O⟩(t) - average|²` is
`∑_{i ≠ j} |c_i|² |c_j|² |O_ij|²`. -/
theorem hasTimeAverage_variance (h : IsEnergyBasis H V E) (hE : DistinctGaps E)
    (O : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    HasTimeAverage
      (fun t => ((‖expVal O (evolve H ψ t) - diagonalAverage V O ψ‖ ^ 2 : ℝ) : ℂ))
      (offDiagonalVariance V O ψ) := by
  set b : ι × ι → ℂ := fun p => if p.1 = p.2 then 0 else
    star (amplitude V ψ p.1) * amplitude V ψ p.2 * matrixElement V O p.1 p.2 with hb
  set ω : ι × ι → ℝ := fun p => E p.1 - E p.2 with hω
  have h1 : ∀ t : ℝ, expVal O (evolve H ψ t) - diagonalAverage V O ψ =
      ∑ p, b p * Complex.exp ((ω p * Complex.I) * t) := by
    intro t
    have h2 : diagonalAverage V O ψ = ∑ p : ι × ι, if p.1 = p.2 then
        star (amplitude V ψ p.1) * amplitude V ψ p.2 * matrixElement V O p.1 p.2 else 0 := by
      simp only [Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    rw [expVal_evolve h, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 = p.2
    · simp [hb, hp]
    · simp [hb, hω, hp]
  have h3 : ∀ t : ℝ, ((‖expVal O (evolve H ψ t) - diagonalAverage V O ψ‖ ^ 2 : ℝ) : ℂ) =
      ∑ r : (ι × ι) × (ι × ι), b r.1 * star (b r.2) *
        Complex.exp ((((ω r.1 - ω r.2 : ℝ) : ℂ) * Complex.I) * t) := by
    intro t
    rw [h1, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum,
      Fintype.sum_prod_type (α₁ := ι × ι) (α₂ := ι × ι)]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have h4 : (starRingEnd ℂ) (Complex.exp ((ω q * Complex.I) * t)) =
        Complex.exp (-((ω q * Complex.I) * t)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp
    have h5 : Complex.exp ((((ω p - ω q : ℝ) : ℂ) * Complex.I) * t) =
        Complex.exp ((ω p * Complex.I) * t) * Complex.exp (-((ω q * Complex.I) * t)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [map_mul, h4, h5, Complex.star_def]
    ring
  simp only [h3]
  convert hasTimeAverage_sum (fun r : (ι × ι) × (ι × ι) => b r.1 * star (b r.2))
    (fun r => ω r.1 - ω r.2) using 1
  rw [Fintype.sum_prod_type]
  have h6 : ∀ p : ι × ι, (∑ q, if ω p - ω q = 0 then b p * star (b q) else 0) =
      ((‖b p‖ ^ 2 : ℝ) : ℂ) := by
    intro p
    rw [Finset.sum_eq_single p]
    · rw [sub_self, ite_eq_left rfl, Complex.star_def, Complex.mul_conj']
      push_cast
      rfl
    · intro q _ hq
      by_cases hp : p.1 = p.2
      · simp [hb, hp]
      · rw [ite_eq_right]
        intro hpq
        obtain ⟨h7, h8⟩ := hE p.1 p.2 q.1 q.2 hp (sub_eq_zero.1 hpq)
        exact hq (Prod.ext h7.symm h8.symm)
    · simp
  simp only [h6]
  rw [← Complex.ofReal_sum, offDiagonalVariance, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [hb, hij]
  · simp only [hb, hij, ite_false, norm_mul, norm_star]
    ring

/-- **The off-diagonal elements bound the fluctuations.** For a unit vector supported on `S` the
variance is at most `δ²` if `|O_ij| ≤ δ` for `i ≠ j` in `S`. -/
theorem offDiagonalVariance_le (h : IsEnergyBasis H V E) {O : Matrix ι ι ℂ} {S : Set ι} {δ : ℝ}
    (hO : OffDiagonalETH V O S δ) {ψ : ι → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hS : ∀ i ∉ S, amplitude V ψ i = 0) : offDiagonalVariance V O ψ ≤ δ ^ 2 := by
  have hs := sum_norm_amplitude_sq h hψ
  calc offDiagonalVariance V O ψ
      ≤ ∑ i, ∑ j, ‖amplitude V ψ i‖ ^ 2 * ‖amplitude V ψ j‖ ^ 2 * δ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · rw [ite_eq_left hij]
          positivity
        · rw [ite_eq_right hij]
          by_cases hi : i ∈ S
          · by_cases hj : j ∈ S
            · exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (hO i hi j hj hij) 2) (by positivity)
            · simp [hS j hj]
          · simp [hS i hi]
    _ = δ ^ 2 := by
        simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hs, one_mul]

/-- **Both conditions together.** In a window where the diagonal elements lie within `ε` of `a` and
the off-diagonal elements are at most `δ`, every unit vector has a time average `L` within `ε` of
`a`, and the time average of `|⟨O⟩(t) - L|²` is at most `δ²`. -/
theorem window_relaxation (h : IsEnergyBasis H V E) (hE : DistinctGaps E) {O : Matrix ι ι ℂ}
    {S : Set ι} {a : ℂ} {ε δ : ℝ} (hd : DiagonalETH V O S a ε) (ho : OffDiagonalETH V O S δ)
    {ψ : ι → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (hS : ∀ i ∉ S, amplitude V ψ i = 0) :
    ∃ (L : ℂ) (v : ℝ), HasTimeAverage (fun t => expVal O (evolve H ψ t)) L ∧ ‖L - a‖ ≤ ε ∧
      HasTimeAverage (fun t => ((‖expVal O (evolve H ψ t) - L‖ ^ 2 : ℝ) : ℂ)) v ∧ v ≤ δ ^ 2 := by
  obtain ⟨L, hL, hLa⟩ := (window_iff_diagonalETH h hE.injective O S a ε).2 hd ψ hψ hS
  obtain rfl := hL.unique (hasTimeAverage_expVal_of_injective h hE.injective O ψ)
  exact ⟨_, _, hL, hLa, hasTimeAverage_variance h hE O ψ, offDiagonalVariance_le h ho hψ hS⟩

/-! ## Conserved charges -/

/-- An observable that commutes with `H` has no matrix elements between different energies. -/
theorem matrixElement_eq_zero_of_commute (h : IsEnergyBasis H V E) {Q : Matrix ι ι ℂ}
    (hQ : Commute Q H) {i j : ι} (hij : E i ≠ E j) : matrixElement V Q i j = 0 := by
  have hVV := mul_eq_one_comm.1 h.unitary
  have h1 : Vᴴ * H = (Matrix.diagonal fun i => (E i : ℂ)) * Vᴴ := by
    nth_rewrite 1 [h.eq_conj]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.unitary, Matrix.one_mul]
  have h2 : (Vᴴ * Q * V) * (Matrix.diagonal fun i => (E i : ℂ)) =
      (Matrix.diagonal fun i => (E i : ℂ)) * (Vᴴ * Q * V) := by
    calc (Vᴴ * Q * V) * (Matrix.diagonal fun i => (E i : ℂ))
        = Vᴴ * (Q * H) * V := by rw [Matrix.mul_assoc, ← h.eigen]; simp only [Matrix.mul_assoc]
      _ = Vᴴ * H * Q * V := by rw [hQ.eq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp only [Matrix.mul_assoc]
  have h3 := congrFun (congrFun h2 i) j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h3
  have h4 : ((E j : ℂ) - E i) * matrixElement V Q i j = 0 := by
    rw [matrixElement]
    linear_combination h3
  exact (mul_eq_zero.1 h4).resolve_left
    (sub_ne_zero.2 fun h5 => hij (Complex.ofReal_injective h5).symm)

/-- **A conserved charge does not relax:** its expectation value is constant in time, for every
spectrum and every state. -/
theorem expVal_evolve_of_commute (h : IsEnergyBasis H V E) {Q : Matrix ι ι ℂ} (hQ : Commute Q H)
    (ψ : ι → ℂ) (t : ℝ) : expVal Q (evolve H ψ t) = expVal Q ψ := by
  have h0 : expVal Q ψ = ∑ p : ι × ι,
      star (amplitude V ψ p.1) * amplitude V ψ p.2 * matrixElement V Q p.1 p.2 := by
    nth_rewrite 1 [← mulVec_amplitude h ψ]
    rw [expVal_mulVec, Fintype.sum_prod_type]
  rw [h0, expVal_evolve h]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : E p.1 = E p.2
  · simp [hp]
  · simp [matrixElement_eq_zero_of_commute h hQ hp]

/-- **The conserved-charge exception.** If an observable commutes with `H` and two of its diagonal
elements in the window differ, then for every candidate value `a` there is an energy eigenstate in
the window whose expectation value is constant in time and different from `a`. -/
theorem conserved_not_relaxed (h : IsEnergyBasis H V E) {Q : Matrix ι ι ℂ} (hQ : Commute Q H)
    {S : Set ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (hij : matrixElement V Q i i ≠ matrixElement V Q j j) (a : ℂ) :
    ∃ ψ : ι → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ (∀ k ∉ S, amplitude V ψ k = 0) ∧
      ∃ b ≠ a, ∀ t, expVal Q (evolve H ψ t) = b := by
  have key : ∀ k ∈ S, matrixElement V Q k k ≠ a → ∃ ψ : ι → ℂ, star ψ ⬝ᵥ ψ = 1 ∧
      (∀ k ∉ S, amplitude V ψ k = 0) ∧ ∃ b ≠ a, ∀ t, expVal Q (evolve H ψ t) = b := by
    intro k hk hka
    refine ⟨V *ᵥ Pi.single k 1, unit_col h k, fun l hl => ?_, _, hka, fun t => ?_⟩
    · rw [amplitude_col h]
      exact Pi.single_eq_of_ne (fun hlk : l = k => hl (hlk ▸ hk)) _
    · rw [expVal_evolve_of_commute h hQ, expVal_mulVec, Finset.sum_eq_single k,
        Finset.sum_eq_single k]
      · simp
      · intro l _ hl
        simp [hl]
      · simp
      · intro l _ hl
        simp [hl]
      · simp
  by_cases h1 : matrixElement V Q i i = a
  · exact key j hj fun h2 => hij (h1.trans h2.symm)
  · exact key i hi h1

end SKEFTHawking.ETH
