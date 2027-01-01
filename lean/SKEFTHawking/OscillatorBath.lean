import SKEFTHawking.FiniteBandResponse

/-!
# Eliminating a finite oscillator bath: memory kernel, force and the memoryless approximation

Two Hamiltonian models with finitely many bath oscillators are treated.

## Position coupling (Caldeira and Leggett)

A coordinate `Q` with momentum `P`, mass `M` and potential `V` is coupled to oscillators of mass
`m_j` and frequency `ω_j`:

`H = P²/2M + V(Q) + Σ_j [p_j²/2m_j + (m_j ω_j²/2) (q_j - c_j Q/(m_j ω_j²))²]`.

The square includes the counterterm in `Q²`.

* `Bath.isMotion_iff`: Hamilton's equations, written with the partial derivatives of `H`, are the
  Newton equations of the coupled system.
* `Bath.IsMotion.energy_eq`: `H` is conserved.
* `Bath.IsMotion.bath_position_eq`: one oscillator, eliminated by variation of constants.
* `Bath.IsMotion.hasDerivAt_momentum`: **the generalized Langevin equation**
  `P'(t) = -V'(Q) - ∫₀ᵗ γ(t - s) P(s)/M ds + F(t) - γ(t) Q(0)` with the kernel
  `γ(t) = Σ_j c_j²/(m_j ω_j²) cos ω_j t`. The force `F` depends on the initial values of the bath
  only, and `-γ(t) Q(0)` is the initial slip.
* `Bath.IsMotion.abs_friction_error_le`: the error made when the memory term is replaced by the
  friction `Γ P(t)/M`, in terms of `R(t) = Γ - ∫₀ᵗ γ`.
* `twoBath`, `twoBath_isMotion`: an explicit motion with two oscillators.

## Excitation exchange (the rotating-wave form)

The amplitudes of a mode `a` and of bath modes `b_j` obey `i a' = ω₀ a + Σ_j g_j b_j` and
`i b_j' = ω_j b_j + conj g_j a`. These are the equations of the mean amplitudes, and of the
Heisenberg operators, for the Hamiltonian `ω₀ a†a + Σ_j ω_j b_j†b_j + Σ_j (g_j a†b_j + h.c.)` in
units of `ℏ`. That statement about operators is not formalized.

* `exists_isAmplitude`, `IsAmplitude.excitation_eq`: solutions exist for all initial values, and the
  number of excitations is conserved.
* `IsAmplitude.hasDerivAt_mode`: the bath eliminated, with `K(t) = Σ_j |g_j|² exp(-i ω_j t)`.
* `norm_memory_sub_exp_le`: the **memoryless approximation** for an arbitrary continuous kernel `k`.
  With `R(t) = Γ - ∫₀ᵗ k`, a response of modulus at most one on `[0, t]` and a rate with `Re Γ ≥ 0`,
  the response differs from `exp(-Γ t)` by at most `∫₀ᵗ |R| · (1 + t ∫₀ᵗ |k|)`.
* `norm_memory_sub_memory_le`: two kernels within `δ` of each other on `[0, T]` give responses
  within `(δ T²/2) exp (C T²)` at `T`, where `C` bounds the second kernel and the first response has
  modulus at most one on `[0, T]`.
* `norm_flatBath_sub_exp_le`, `exists_modes_markov`: for `n` equally spaced modes on a band of half
  width `W` the response is within `(4/π) γ/W` of `exp(-γ t)`, up to an explicit error of order
  `1/n` at fixed time. The continuum estimate is the one of `FiniteBandResponse`.

The position-coupled model is that of Ford, Kac and Mazur, J. Math. Phys. 6, 504 (1965), Zwanzig,
J. Stat. Phys. 9, 215 (1973), and Caldeira and Leggett, Ann. Phys. 149, 374 (1983). The exchange
model is that of Friedrichs, Weisskopf and Wigner. These attributions are given from memory. The
rotating-wave part follows sections 2, 4 and 7 of `E1_HAMILTONIAN_BATH_MEMORY_MARKOV_ERROR.md` in
`docs/audits/2026-10-17-publication-substance-construction/`. That note does not contain the
position-coupled model.

Not covered: the existence of motions of the position-coupled model beyond the example `twoBath`,
the error that the memoryless approximation makes in the trajectory (`abs_friction_error_le` bounds
the force along the exact motion), thermal averages and the noise correlations of `F`, operators on
Fock space, infinite baths as Hamiltonian systems, and bounds for times beyond the recurrence time
of a finite bath. A finite bath has no decay at late times, so each comparison with friction is a
statement at finite time.
-/

noncomputable section

namespace SKEFTHawking.OscillatorBath

open MeasureTheory Set Filter Topology intervalIntegral

/-! ## Memory integrals -/

/-- The primitive defect `R(t) = Γ - ∫₀ᵗ k` of a memory kernel `k` against the rate `Γ`. -/
def residual {𝕜 : Type*} [RCLike 𝕜] (Γ : 𝕜) (k : ℝ → 𝕜) (t : ℝ) : 𝕜 := Γ - ∫ s in (0 : ℝ)..t, k s

section Memory

variable {𝕜 : Type*} [RCLike 𝕜] {k : ℝ → 𝕜}

lemma hasDerivAt_residual (hk : Continuous k) (Γ : 𝕜) (t : ℝ) :
    HasDerivAt (residual Γ k) (-k t) t := by
  have h : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, k s) (k t) t :=
    integral_hasDerivAt_right (hk.intervalIntegrable _ _)
      hk.stronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  exact h.const_sub Γ

lemma continuous_residual (hk : Continuous k) (Γ : 𝕜) : Continuous (residual Γ k) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_residual hk Γ t).continuousAt

/-- **The memory term is friction plus a remainder**, by integration by parts:
`∫₀ᵗ k(t - s) f(s) ds = Γ f(t) - R(t) f(0) - ∫₀ᵗ R(t - s) f'(s) ds`. -/
theorem memory_eq_friction_sub (hk : Continuous k) (Γ : 𝕜) {f f' : ℝ → 𝕜} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s ∈ Icc 0 t, HasDerivAt f (f' s) s) (hf' : ContinuousOn f' (Icc 0 t)) :
    ∫ s in (0 : ℝ)..t, k (t - s) * f s =
      Γ * f t - residual Γ k t * f 0 - ∫ s in (0 : ℝ)..t, residual Γ k (t - s) * f' s := by
  have hR := continuous_residual hk Γ
  have hfc : ContinuousOn f (Icc 0 t) := fun s hs => (hf s hs).continuousAt.continuousWithinAt
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => residual Γ k (t - s) * f s)
      (k (t - s) * f s + residual Γ k (t - s) * f' s) s := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    have h1 : HasDerivAt (fun s => residual Γ k (t - s)) (k (t - s)) s :=
      ((hasDerivAt_residual hk Γ (t - s)).scomp s ((hasDerivAt_id s).const_sub t)).congr_deriv
        (by simp)
    exact h1.mul (hf s hs)
  have i1 : IntervalIntegrable (fun s => k (t - s) * f s) volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht
      ((hk.comp (continuous_const.sub continuous_id)).continuousOn.mul hfc)
  have i2 : IntervalIntegrable (fun s => residual Γ k (t - s) * f' s) volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht
      ((hR.comp (continuous_const.sub continuous_id)).continuousOn.mul hf')
  have h := integral_eq_sub_of_hasDerivAt hd (i1.add i2)
  rw [intervalIntegral.integral_add i1 i2, sub_self, sub_zero] at h
  have h0 : residual Γ k 0 = Γ := by rw [residual, integral_same, sub_zero]
  rw [h0] at h
  linear_combination h

/-- A memory integral is at most the integral of the kernel times a bound on the other factor. -/
lemma norm_memory_le {f h : ℝ → 𝕜} (hf : Continuous f) {C s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hC : ∀ u ∈ Icc 0 s, ‖h u‖ ≤ C) :
    ‖∫ u in (0 : ℝ)..s, f (s - u) * h u‖ ≤ (∫ u in (0 : ℝ)..t, ‖f u‖) * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hs⟩)
  have hn : Continuous fun u => ‖f (s - u)‖ * C :=
    (hf.comp (continuous_const.sub continuous_id)).norm.mul continuous_const
  have h1 : ‖∫ u in (0 : ℝ)..s, f (s - u) * h u‖ ≤ ∫ u in (0 : ℝ)..s, ‖f (s - u)‖ * C := by
    refine norm_integral_le_of_norm_le hs (ae_of_all _ fun u hu => ?_)
      (hn.intervalIntegrable _ _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC u ⟨hu.1.le, hu.2⟩) (norm_nonneg _)
  refine h1.trans ?_
  rw [intervalIntegral.integral_mul_const, integral_comp_sub_left (fun u => ‖f u‖) s, sub_self,
    sub_zero]
  exact mul_le_mul_of_nonneg_right (integral_mono_interval le_rfl hs hst
    (ae_of_all _ fun _ => norm_nonneg _) (hf.norm.intervalIntegrable _ _)) hC0

end Memory

/-! ## Position coupling -/

/-- A finite set of bath oscillators: masses, frequencies and coupling constants. -/
structure Bath (ι : Type*) where
  /-- The masses `m_j`. -/
  mass : ι → ℝ
  /-- The angular frequencies `ω_j`. -/
  freq : ι → ℝ
  /-- The coupling constants `c_j`. -/
  coupling : ι → ℝ
  mass_pos : ∀ j, 0 < mass j
  freq_pos : ∀ j, 0 < freq j

namespace Bath

variable {ι : Type*} [Fintype ι] (B : Bath ι)

/-- The shift `c_j / (m_j ω_j²)` of the rest position of oscillator `j` per unit of `Q`. -/
def shift (j : ι) : ℝ := B.coupling j / (B.mass j * B.freq j ^ 2)

/-- The Hamiltonian
`P²/2M + V(Q) + Σ_j [p_j²/2m_j + (m_j ω_j²/2) (q_j - c_j Q/(m_j ω_j²))²]`. -/
def energy (M : ℝ) (V : ℝ → ℝ) (Q P : ℝ) (q p : ι → ℝ) : ℝ :=
  P ^ 2 / (2 * M) + V Q + ∑ j, (p j ^ 2 / (2 * B.mass j) +
    B.mass j * B.freq j ^ 2 / 2 * (q j - B.shift j * Q) ^ 2)

/-- Hamilton's equations for `energy`: every velocity is the partial derivative of the Hamiltonian
in the momentum, and every force is minus the partial derivative in the position. -/
structure IsMotion [DecidableEq ι] (M : ℝ) (V : ℝ → ℝ) (Q P : ℝ → ℝ) (q p : ℝ → ι → ℝ) :
    Prop where
  position : ∀ t, HasDerivAt Q (deriv (fun x => B.energy M V (Q t) x (q t) (p t)) (P t)) t
  momentum : ∀ t, HasDerivAt P (-deriv (fun x => B.energy M V x (P t) (q t) (p t)) (Q t)) t
  bathPosition : ∀ t j, HasDerivAt (fun s => q s j)
    (deriv (fun x => B.energy M V (Q t) (P t) (q t) (Function.update (p t) j x)) (p t j)) t
  bathMomentum : ∀ t j, HasDerivAt (fun s => p s j)
    (-deriv (fun x => B.energy M V (Q t) (P t) (Function.update (q t) j x) (p t)) (q t j)) t

omit [Fintype ι] in
lemma coupling_eq (j : ι) : B.mass j * B.freq j ^ 2 * B.shift j = B.coupling j := by
  have h1 := (B.mass_pos j).ne'
  have h2 := (B.freq_pos j).ne'
  rw [shift]
  field_simp

section Partial

variable {M : ℝ} {V : ℝ → ℝ} {Q P : ℝ} {q p : ι → ℝ}

lemma deriv_energy_momentum : deriv (fun x => B.energy M V Q x q p) P = P / M := by
  have h : HasDerivAt (fun x => B.energy M V Q x q p) (2 * P / (2 * M)) P := by
    simpa [energy] using
      (((hasDerivAt_pow 2 P).div_const (2 * M)).add_const (V Q)).add_const (∑ j,
        (p j ^ 2 / (2 * B.mass j) + B.mass j * B.freq j ^ 2 / 2 * (q j - B.shift j * Q) ^ 2))
  rw [h.deriv, mul_div_mul_left _ _ two_ne_zero]

lemma deriv_energy_position (hV : DifferentiableAt ℝ V Q) :
    deriv (fun x => B.energy M V x P q p) Q =
      deriv V Q - ∑ j, B.coupling j * (q j - B.shift j * Q) := by
  have hj : ∀ j ∈ Finset.univ, HasDerivAt (fun x => p j ^ 2 / (2 * B.mass j) +
      B.mass j * B.freq j ^ 2 / 2 * (q j - B.shift j * x) ^ 2)
      (-(B.coupling j * (q j - B.shift j * Q))) Q := by
    intro j _
    have h1 : HasDerivAt (fun x => q j - B.shift j * x) (-(B.shift j)) Q := by
      simpa using ((hasDerivAt_id Q).const_mul (B.shift j)).const_sub (q j)
    refine (((h1.fun_pow 2).const_mul (B.mass j * B.freq j ^ 2 / 2)).const_add
      (p j ^ 2 / (2 * B.mass j))).congr_deriv ?_
    rw [← B.coupling_eq j]
    push_cast
    ring
  have h := (hV.hasDerivAt.const_add (P ^ 2 / (2 * M))).add (HasDerivAt.fun_sum hj)
  rw [Finset.sum_neg_distrib, ← sub_eq_add_neg] at h
  exact h.deriv

lemma deriv_energy_bathMomentum [DecidableEq ι] (j : ι) :
    deriv (fun x => B.energy M V Q P q (Function.update p j x)) (p j) = p j / B.mass j := by
  have hi : ∀ i ∈ Finset.univ, HasDerivAt (fun x => Function.update p j x i ^ 2 /
      (2 * B.mass i) + B.mass i * B.freq i ^ 2 / 2 * (q i - B.shift i * Q) ^ 2)
      (if i = j then p j / B.mass j else 0) (p j) := by
    intro i _
    by_cases h : i = j
    · subst h
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / (2 * B.mass i) +
          B.mass i * B.freq i ^ 2 / 2 * (q i - B.shift i * Q) ^ 2)
          (2 * p i / (2 * B.mass i)) (p i) := by
        simpa using ((hasDerivAt_pow 2 (p i)).div_const (2 * B.mass i)).add_const
          (B.mass i * B.freq i ^ 2 / 2 * (q i - B.shift i * Q) ^ 2)
      rw [mul_div_mul_left _ _ two_ne_zero] at h1
      simpa only [Function.update_self, ite_true] using h1
    · simpa only [Function.update_of_ne h, h, ite_false] using hasDerivAt_const (p j) _
  have h := (HasDerivAt.fun_sum hi).const_add (P ^ 2 / (2 * M) + V Q)
  rw [Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j)] at h
  exact h.deriv

lemma deriv_energy_bathPosition [DecidableEq ι] (j : ι) :
    deriv (fun x => B.energy M V Q P (Function.update q j x) p) (q j) =
      B.mass j * B.freq j ^ 2 * (q j - B.shift j * Q) := by
  have hi : ∀ i ∈ Finset.univ, HasDerivAt (fun x => p i ^ 2 / (2 * B.mass i) +
      B.mass i * B.freq i ^ 2 / 2 * (Function.update q j x i - B.shift i * Q) ^ 2)
      (if i = j then B.mass j * B.freq j ^ 2 * (q j - B.shift j * Q) else 0) (q j) := by
    intro i _
    by_cases h : i = j
    · subst h
      have h1 : HasDerivAt (fun x : ℝ => p i ^ 2 / (2 * B.mass i) +
          B.mass i * B.freq i ^ 2 / 2 * (x - B.shift i * Q) ^ 2)
          (B.mass i * B.freq i ^ 2 * (q i - B.shift i * Q)) (q i) := by
        refine (((((hasDerivAt_id (q i)).sub_const (B.shift i * Q)).fun_pow 2).const_mul
          (B.mass i * B.freq i ^ 2 / 2)).const_add (p i ^ 2 / (2 * B.mass i))).congr_deriv ?_
        simp only [id]
        push_cast
        ring
      simpa only [Function.update_self, ite_true] using h1
    · simpa only [Function.update_of_ne h, h, ite_false] using hasDerivAt_const (q j) _
  have h := (HasDerivAt.fun_sum hi).const_add (P ^ 2 / (2 * M) + V Q)
  rw [Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j)] at h
  exact h.deriv

end Partial

variable [DecidableEq ι] {B} {M : ℝ} {V : ℝ → ℝ} {Q P : ℝ → ℝ} {q p : ℝ → ι → ℝ}

/-- **Hamilton's equations of the coupled system** are `Q' = P/M`,
`P' = -V'(Q) + Σ_j c_j (q_j - c_j Q/(m_j ω_j²))`, `q_j' = p_j/m_j` and
`p_j' = -m_j ω_j² q_j + c_j Q`. -/
theorem isMotion_iff (hV : Differentiable ℝ V) : B.IsMotion M V Q P q p ↔
    (∀ t, HasDerivAt Q (P t / M) t) ∧
    (∀ t, HasDerivAt P (-deriv V (Q t) + ∑ j, B.coupling j * (q t j - B.shift j * Q t)) t) ∧
    (∀ t j, HasDerivAt (fun s => q s j) (p t j / B.mass j) t) ∧
    ∀ t j, HasDerivAt (fun s => p s j)
      (-(B.mass j * B.freq j ^ 2 * q t j) + B.coupling j * Q t) t := by
  have e1 : ∀ t, -(deriv V (Q t) - ∑ j, B.coupling j * (q t j - B.shift j * Q t)) =
      -deriv V (Q t) + ∑ j, B.coupling j * (q t j - B.shift j * Q t) := fun t => by ring
  have e2 : ∀ t j, -(B.mass j * B.freq j ^ 2 * (q t j - B.shift j * Q t)) =
      -(B.mass j * B.freq j ^ 2 * q t j) + B.coupling j * Q t := fun t j => by
    rw [← B.coupling_eq j]
    ring
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    simp only [deriv_energy_momentum, deriv_energy_position B (hV _), deriv_energy_bathMomentum,
      deriv_energy_bathPosition, e1, e2] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    constructor <;>
      simpa only [deriv_energy_momentum, deriv_energy_position B (hV _),
        deriv_energy_bathMomentum, deriv_energy_bathPosition, e1, e2]

/-- **Conservation of energy** along every motion of the coupled system. -/
theorem IsMotion.energy_eq (h : B.IsMotion M V Q P q p) (hV : Differentiable ℝ V) (t : ℝ) :
    B.energy M V (Q t) (P t) (q t) (p t) = B.energy M V (Q 0) (P 0) (q 0) (p 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := (isMotion_iff hV).1 h
  have hd : ∀ t, HasDerivAt (fun t => B.energy M V (Q t) (P t) (q t) (p t)) 0 t := by
    intro t
    have hj : ∀ j ∈ Finset.univ, HasDerivAt (fun t => p t j ^ 2 / (2 * B.mass j) +
        B.mass j * B.freq j ^ 2 / 2 * (q t j - B.shift j * Q t) ^ 2)
        (-(P t / M * (B.coupling j * (q t j - B.shift j * Q t)))) t := by
      intro j _
      have hm := (B.mass_pos j).ne'
      refine (((h4 t j).fun_pow 2).div_const (2 * B.mass j)).add
        ((((h3 t j).sub ((h1 t).const_mul (B.shift j))).fun_pow 2).const_mul
          (B.mass j * B.freq j ^ 2 / 2)) |>.congr_deriv ?_
      simp only [Pi.sub_apply]
      rw [← B.coupling_eq j]
      push_cast
      field_simp
      ring
    refine ((((h2 t).fun_pow 2).div_const (2 * M)).add
      ((hV (Q t)).hasDerivAt.comp t (h1 t))).add (HasDerivAt.fun_sum hj) |>.congr_deriv ?_
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    generalize ∑ j, B.coupling j * (q t j - B.shift j * Q t) = S
    push_cast
    rcases eq_or_ne M 0 with rfl | hM
    · simp
    · field_simp
      ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0

/-- **One oscillator eliminated** by variation of constants: its displacement from the rest position
`c_j Q(t)/(m_j ω_j²)` is a free oscillation from the initial values, minus a memory integral over
the velocity `P/M` of the system. -/
theorem IsMotion.bath_position_eq (h : B.IsMotion M V Q P q p) (hV : Differentiable ℝ V) (t : ℝ)
    (j : ι) : q t j - B.shift j * Q t =
      (q 0 j - B.shift j * Q 0) * Real.cos (B.freq j * t) +
        p 0 j / (B.mass j * B.freq j) * Real.sin (B.freq j * t) -
        B.shift j * ∫ s in (0 : ℝ)..t, Real.cos (B.freq j * (t - s)) * (P s / M) := by
  obtain ⟨h1, h2, h3, h4⟩ := (isMotion_iff hV).1 h
  have hm := (B.mass_pos j).ne'
  have hw := (B.freq_pos j).ne'
  have hP : Continuous P := continuous_iff_continuousAt.2 fun s => (h2 s).continuousAt
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s =>
      (q s j - B.shift j * Q s) * Real.cos (B.freq j * (t - s)) +
        p s j / (B.mass j * B.freq j) * Real.sin (B.freq j * (t - s)))
      (-B.shift j * (Real.cos (B.freq j * (t - s)) * (P s / M))) s := by
    intro s _
    have ha : HasDerivAt (fun s => B.freq j * (t - s)) (-B.freq j) s := by
      simpa using ((hasDerivAt_id s).const_sub t).const_mul (B.freq j)
    refine (((h3 s j).sub ((h1 s).const_mul (B.shift j))).mul ha.cos).add
      (((h4 s j).div_const (B.mass j * B.freq j)).mul ha.sin) |>.congr_deriv ?_
    simp only [Pi.sub_apply]
    rw [← B.coupling_eq j]
    field_simp
    ring
  have hc : Continuous fun s => -B.shift j * (Real.cos (B.freq j * (t - s)) * (P s / M)) := by
    fun_prop
  have hI := integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hI
  simp only [sub_self, mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero, sub_zero] at hI
  linear_combination -hI

/-- **The memory kernel** `γ(t) = Σ_j c_j²/(m_j ω_j²) cos ω_j t`. -/
def frictionKernel (B : Bath ι) (t : ℝ) : ℝ :=
  ∑ j, B.coupling j ^ 2 / (B.mass j * B.freq j ^ 2) * Real.cos (B.freq j * t)

/-- The force of the free bath on the system,
`F(t) = Σ_j c_j (q_j(0) cos ω_j t + p_j(0)/(m_j ω_j) sin ω_j t)`. -/
def freeForce (B : Bath ι) (q₀ p₀ : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ j, B.coupling j * (q₀ j * Real.cos (B.freq j * t) +
    p₀ j / (B.mass j * B.freq j) * Real.sin (B.freq j * t))

omit [DecidableEq ι] in
lemma continuous_frictionKernel (B : Bath ι) : Continuous B.frictionKernel := by
  unfold frictionKernel
  fun_prop

/-- **The generalized Langevin equation**, exact for every motion of the coupled Hamiltonian system:
`P'(t) = -V'(Q(t)) - ∫₀ᵗ γ(t - s) P(s)/M ds + F(t) - γ(t) Q(0)`. The last term is the initial slip.
It combines with `F` into the force of a free bath with the initial displacements
`q_j(0) - c_j Q(0)/(m_j ω_j²)`. -/
theorem IsMotion.hasDerivAt_momentum (h : B.IsMotion M V Q P q p) (hV : Differentiable ℝ V)
    (t : ℝ) : HasDerivAt P (-deriv V (Q t) -
      (∫ s in (0 : ℝ)..t, B.frictionKernel (t - s) * (P s / M)) +
        (B.freeForce (q 0) (p 0) t - B.frictionKernel t * Q 0)) t := by
  obtain ⟨-, h2, -, -⟩ := (isMotion_iff hV).1 h
  refine (h2 t).congr_deriv ?_
  have hP : Continuous P := continuous_iff_continuousAt.2 fun s => (h2 s).continuousAt
  have hsq : ∀ j, B.coupling j * B.shift j = B.coupling j ^ 2 / (B.mass j * B.freq j ^ 2) := by
    intro j
    rw [shift]
    ring
  have hI : ∫ s in (0 : ℝ)..t, B.frictionKernel (t - s) * (P s / M) =
      ∑ j, B.coupling j * B.shift j *
        ∫ s in (0 : ℝ)..t, Real.cos (B.freq j * (t - s)) * (P s / M) := by
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum fun j _ =>
      (by fun_prop : Continuous fun s => B.coupling j * B.shift j *
        (Real.cos (B.freq j * (t - s)) * (P s / M))).intervalIntegrable _ _]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [frictionKernel, Finset.sum_mul, hsq, mul_assoc]
  rw [hI, freeForce, frictionKernel, Finset.sum_mul, ← Finset.sum_sub_distrib, sub_add_eq_add_sub,
    add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.bath_position_eq hV t j, ← hsq]
  ring

omit [DecidableEq ι] in
/-- The defect of the kernel against a friction coefficient `Γ`:
`R(t) = Γ - Σ_j c_j²/(m_j ω_j³) sin ω_j t`. -/
theorem residual_frictionKernel (B : Bath ι) (Γ t : ℝ) : residual Γ B.frictionKernel t =
    Γ - ∑ j, B.coupling j ^ 2 / (B.mass j * B.freq j ^ 3) * Real.sin (B.freq j * t) := by
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => ∑ j, B.coupling j ^ 2 /
      (B.mass j * B.freq j ^ 3) * Real.sin (B.freq j * s)) (B.frictionKernel s) s := by
    intro s _
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hm := (B.mass_pos j).ne'
    have hw := (B.freq_pos j).ne'
    have ha : HasDerivAt (fun s => B.freq j * s) (B.freq j) s := by
      simpa using (hasDerivAt_id s).const_mul (B.freq j)
    refine (ha.sin.const_mul _).congr_deriv ?_
    field_simp
  rw [residual, integral_eq_sub_of_hasDerivAt hd
    (B.continuous_frictionKernel.intervalIntegrable _ _)]
  simp

/-- **Error of the memoryless approximation.** Replace the memory term by the friction `Γ P(t)/M`.
If the acceleration `P'/M` is at most `A` on `[0, t]`, the force changes by at most
`|R(t)| |P(0)/M| + A ∫₀ᵗ |R|` with `R(t) = Γ - ∫₀ᵗ γ`. The bound is useful while both `R(t)` and
`A ∫₀ᵗ |R|` are small. For a finite bath `∫₀ᵗ |R|` grows without limit at late times, unless `Γ = 0`
and all couplings vanish (a remark). The bound is on the force along the exact motion and not on
the distance between two trajectories. -/
theorem IsMotion.abs_friction_error_le (h : B.IsMotion M V Q P q p) (hV : ContDiff ℝ 1 V)
    (Γ : ℝ) {A t : ℝ} (ht : 0 ≤ t) (hA : ∀ s ∈ Icc 0 t, |deriv P s / M| ≤ A) :
    |deriv P t - (-deriv V (Q t) - Γ * (P t / M) +
      (B.freeForce (q 0) (p 0) t - B.frictionKernel t * Q 0))| ≤
      |residual Γ B.frictionKernel t| * |P 0 / M| +
        (∫ s in (0 : ℝ)..t, |residual Γ B.frictionKernel s|) * A := by
  have hVd := hV.differentiable one_ne_zero
  obtain ⟨h1, h2, h3, h4⟩ := (isMotion_iff hVd).1 h
  have hk := B.continuous_frictionKernel
  have hQ : Continuous Q := continuous_iff_continuousAt.2 fun s => (h1 s).continuousAt
  have hq : ∀ j, Continuous fun s => q s j := fun j =>
    continuous_iff_continuousAt.2 fun s => (h3 s j).continuousAt
  have hdP : Continuous (deriv P) := by
    rw [show deriv P = _ from funext fun s => (h2 s).deriv]
    have h5 : Continuous fun s => deriv V (Q s) := (hV.continuous_deriv le_rfl).comp hQ
    fun_prop
  have hparts := memory_eq_friction_sub hk Γ (f := fun s => P s / M) (f' := fun s => deriv P s / M)
    ht (fun s _ => (h2 s).differentiableAt.hasDerivAt.div_const M) (hdP.div_const M).continuousOn
  have hb := norm_memory_le (continuous_residual hk Γ) (h := fun s => deriv P s / M) ht le_rfl hA
  rw [(h.hasDerivAt_momentum hVd t).deriv, hparts]
  have e : ∀ x y z w v I : ℝ, -x - (y - z - I) + w - (-x - y + w) = z + I := fun x y z w _ I => by
    ring
  rw [e _ _ _ _ 0]
  refine (abs_add_le _ _).trans (add_le_add (abs_mul _ _).le ?_)
  simpa only [Real.norm_eq_abs] using hb

end Bath

/-! ### Two oscillators -/

/-- A bath of two oscillators of unit mass with frequencies 2 and 3 and couplings 6 and 12. -/
def twoBath : Bath (Fin 2) where
  mass := fun _ => 1
  freq := ![2, 3]
  coupling := ![6, 12]
  mass_pos := fun _ => one_pos
  freq_pos := fun j => by fin_cases j <;> norm_num

/-- The kernel of `twoBath` is `9 cos 2t + 16 cos 3t`. -/
theorem twoBath_frictionKernel (t : ℝ) :
    twoBath.frictionKernel t = 9 * Real.cos (2 * t) + 16 * Real.cos (3 * t) := by
  simp only [Bath.frictionKernel, twoBath, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- **An explicit motion of a system with two bath oscillators.** In the potential `3 Q²` and for
`M = 1`, the motion `Q = cos t`, `q = (2 cos t, (3/2) cos t)` solves Hamilton's equations. So the
hypotheses of the theorems on `Bath.IsMotion` hold for a motion that is not constant. -/
theorem twoBath_isMotion : twoBath.IsMotion 1 (fun x => 3 * x ^ 2) Real.cos (fun t => -Real.sin t)
    (fun t => ![2 * Real.cos t, 3 / 2 * Real.cos t])
    (fun t => ![-(2 * Real.sin t), -(3 / 2 * Real.sin t)]) := by
  have hV : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 3 * x ^ 2) (6 * x) x := fun x => by
    refine ((hasDerivAt_pow 2 x).const_mul 3).congr_deriv ?_
    push_cast
    ring
  refine (Bath.isMotion_iff fun x => (hV x).differentiableAt).2 ⟨fun t => ?_, fun t => ?_,
    fun t j => ?_, fun t j => ?_⟩
  · simpa using Real.hasDerivAt_cos t
  · refine (Real.hasDerivAt_sin t).neg.congr_deriv ?_
    rw [(hV _).deriv]
    simp only [Bath.shift, twoBath, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · fin_cases j
    · refine ((Real.hasDerivAt_cos t).const_mul 2).congr_deriv ?_
      simp [twoBath]
    · refine ((Real.hasDerivAt_cos t).const_mul (3 / 2)).congr_deriv ?_
      simp [twoBath]
  · fin_cases j
    · refine ((Real.hasDerivAt_sin t).const_mul 2).neg.congr_deriv ?_
      change -(2 * Real.cos t) = -(1 * 2 ^ 2 * (2 * Real.cos t)) + 6 * Real.cos t
      ring
    · refine ((Real.hasDerivAt_sin t).const_mul (3 / 2)).neg.congr_deriv ?_
      change -(3 / 2 * Real.cos t) = -(1 * 3 ^ 2 * (3 / 2 * Real.cos t)) + 12 * Real.cos t
      ring

/-! ## The memoryless approximation of a memory equation -/

/-- `g` solves `g'(t) = -∫₀ᵗ k(t - s) g(s) ds` for `t ≥ 0` with `g(0) = 1`. -/
def IsResponse (k g : ℝ → ℂ) : Prop :=
  g 0 = 1 ∧ ∀ s, 0 ≤ s → HasDerivAt g (-∫ u in (0 : ℝ)..s, k (s - u) * g u) s

section Response

variable {k g : ℝ → ℂ}

lemma IsResponse.continuous_max (hg : IsResponse k g) : Continuous fun s => g (max s 0) := by
  have h1 : ContinuousOn g (Ici 0) := fun x hx => (hg.2 x hx).continuousAt.continuousWithinAt
  exact h1.comp_continuous (by fun_prop) fun x => mem_Ici.mpr (le_max_right x 0)

lemma IsResponse.continuousOn_rate (hk : Continuous k) (hg : IsResponse k g) :
    ContinuousOn (fun s => -∫ u in (0 : ℝ)..s, k (s - u) * g u) (Ici 0) := by
  have hc : Continuous fun s => -∫ u in (0 : ℝ)..s, k (s - u) * g (max u 0) :=
    (continuous_parametric_intervalIntegral_of_continuous
      (f := fun s u : ℝ => k (s - u) * g (max u 0))
      ((hk.comp (continuous_fst.sub continuous_snd)).mul (hg.continuous_max.comp continuous_snd))
      continuous_id).neg
  refine hc.continuousOn.congr fun s hs => ?_
  have hs' : 0 ≤ s := hs
  congr 1
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hs'] at hu
  simp only [max_eq_left hu.1]

/-- **The memoryless approximation, for every continuous kernel.** Let `g` be a response of modulus
at most one, and let `Γ` be a rate with `Re Γ ≥ 0`. With `R(t) = Γ - ∫₀ᵗ k`,
`|g(t) - exp(-Γ t)| ≤ ∫₀ᵗ |R| · (1 + t ∫₀ᵗ |k|)`.
The bound is small when `∫₀ᵗ |R|` is small, that is, when `∫₀ᵗ k` settles to `Γ` in a time much
shorter than `1/|Γ|`, and `t ∫₀ᵗ |k|` stays bounded. A short kernel alone is not enough. Nothing is
assumed on the sign of `k`. -/
theorem norm_memory_sub_exp_le (hk : Continuous k) {Γ : ℂ} (hΓ : 0 ≤ Γ.re) (hg : IsResponse k g)
    {t : ℝ} (ht : 0 ≤ t) (hb : ∀ s ∈ Icc 0 t, ‖g s‖ ≤ 1) :
    ‖g t - Complex.exp (-(Γ * t))‖ ≤
      (∫ s in (0 : ℝ)..t, ‖residual Γ k s‖) * (1 + t * ∫ s in (0 : ℝ)..t, ‖k s‖) := by
  set d : ℝ → ℂ := fun s => -∫ u in (0 : ℝ)..s, k (s - u) * g u with hd
  set I := ∫ s in (0 : ℝ)..t, ‖residual Γ k s‖ with hI
  set L := ∫ s in (0 : ℝ)..t, ‖k s‖ with hL
  have hR := continuous_residual hk Γ
  have hdc : ContinuousOn d (Icc 0 t) := (hg.continuousOn_rate hk).mono Icc_subset_Ici_self
  have hgc : ContinuousOn g (Icc 0 t) := fun s hs =>
    (hg.2 s hs.1).continuousAt.continuousWithinAt
  have hdL : ∀ s ∈ Icc 0 t, ‖d s‖ ≤ L := by
    intro s hs
    rw [hd]
    simp only
    rw [norm_neg]
    exact (norm_memory_le hk hs.1 hs.2 fun u hu => hb u ⟨hu.1, hu.2.trans hs.2⟩).trans_eq
      (mul_one _)
  have hrate : ∀ s ∈ Icc 0 t, ‖Γ * g s + d s‖ ≤ ‖residual Γ k s‖ + I * L := by
    intro s hs
    have e := memory_eq_friction_sub hk Γ hs.1 (f := g) (f' := d) (fun u hu => hg.2 u hu.1)
      (hdc.mono (Icc_subset_Icc_right hs.2))
    have e2 : Γ * g s + d s =
        residual Γ k s + ∫ u in (0 : ℝ)..s, residual Γ k (s - u) * d u := by
      rw [show d s = -∫ u in (0 : ℝ)..s, k (s - u) * g u from rfl, e, hg.1]
      ring
    rw [e2]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_memory_le hR hs.1 hs.2
      fun u hu => hdL u ⟨hu.1, hu.2.trans hs.2⟩) _)
  have hder : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s : ℝ => Complex.exp (-(Γ * ((t : ℂ) - s))) * g s)
      (Complex.exp (-(Γ * ((t : ℂ) - s))) * (Γ * g s + d s)) s := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    have h1 : HasDerivAt (fun s : ℝ => -(Γ * ((t : ℂ) - s))) Γ s := by
      refine ((((Complex.ofRealCLM.hasDerivAt (x := s)).const_sub (t : ℂ)).const_mul
        Γ).neg).congr_deriv ?_
      simp
    refine (h1.cexp.mul (hg.2 s hs.1)).congr_deriv ?_
    rw [show d s = -∫ u in (0 : ℝ)..s, k (s - u) * g u from rfl]
    ring
  have hint : IntervalIntegrable
      (fun s : ℝ => Complex.exp (-(Γ * ((t : ℂ) - s))) * (Γ * g s + d s)) volume 0 t := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht (ContinuousOn.mul ?_
      ((continuousOn_const.mul hgc).add hdc))
    exact (by fun_prop : Continuous fun s : ℝ =>
      Complex.exp (-(Γ * ((t : ℂ) - s)))).continuousOn
  have hF := integral_eq_sub_of_hasDerivAt hder hint
  rw [sub_self, mul_zero, neg_zero, Complex.exp_zero, one_mul, Complex.ofReal_zero, sub_zero, hg.1,
    mul_one] at hF
  rw [← hF]
  have hbd : Continuous fun s => ‖residual Γ k s‖ + I * L := hR.norm.add continuous_const
  refine (norm_integral_le_of_norm_le ht (ae_of_all _ fun s hs => ?_)
    (hbd.intervalIntegrable 0 t)).trans_eq ?_
  · rw [norm_mul]
    have h1 : ‖Complex.exp (-(Γ * ((t : ℂ) - s)))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff, ← Complex.ofReal_sub, Complex.neg_re,
        Complex.re_mul_ofReal, neg_nonpos]
      exact mul_nonneg hΓ (sub_nonneg.2 hs.2)
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hrate s ⟨hs.1.le, hs.2⟩)
  · rw [intervalIntegral.integral_add (hR.norm.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, ← hI]
    ring

/-- **Kernels that are close give responses that are close.** If on `[0, T]` the kernels `k₁` and
`k₂` differ by at most `δ`, `|k₂| ≤ C` and the response `g₁` has modulus at most one, then the
responses differ at `T` by at most `(δ T²/2) exp (C T²)`. The bound on `g₁` is needed: for
`k₁ = -δ` and `k₂ = 0` the response `g₁ = cosh (√δ T)` violates the estimate. Because of the
exponential factor the estimate is useful only for very small `δ` once `C T²` is large. -/
theorem norm_memory_sub_memory_le {k₁ k₂ g₁ g₂ : ℝ → ℂ} (hk₁ : Continuous k₁)
    (hk₂ : Continuous k₂) (h₁ : IsResponse k₁ g₁) (h₂ : IsResponse k₂ g₂) {δ C T : ℝ}
    (hT : 0 ≤ T) (hb : ∀ s ∈ Icc 0 T, ‖g₁ s‖ ≤ 1) (hδ : ∀ s ∈ Icc 0 T, ‖k₁ s - k₂ s‖ ≤ δ)
    (hC : ∀ s ∈ Icc 0 T, ‖k₂ s‖ ≤ C) :
    ‖g₁ T - g₂ T‖ ≤ δ * T ^ 2 / 2 * Real.exp (C * T ^ 2) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 ⟨le_rfl, hT⟩)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hT⟩)
  set E : ℝ → ℂ := fun s => g₁ (max s 0) - g₂ (max s 0) with hE
  have hEc : Continuous E := h₁.continuous_max.sub h₂.continuous_max
  have hEe : ∀ s, 0 ≤ s → E s = g₁ s - g₂ s := fun s hs => by rw [hE]; simp only [max_eq_left hs]
  set D : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ‖E s‖ with hD
  have hDnn : ∀ t, 0 ≤ t → 0 ≤ D t := fun t ht => integral_nonneg ht fun _ _ => norm_nonneg _
  have hDmono : ∀ s t, 0 ≤ s → s ≤ t → D s ≤ D t := fun s t hs hst =>
    integral_mono_interval le_rfl hs hst (ae_of_all _ fun _ => norm_nonneg _)
      (hEc.norm.intervalIntegrable _ _)
  set d : ℝ → ℂ := fun s => (-∫ u in (0 : ℝ)..s, k₁ (s - u) * g₁ u) -
    -∫ u in (0 : ℝ)..s, k₂ (s - u) * g₂ u with hd
  have hder : ∀ s, 0 ≤ s → HasDerivAt (fun s => g₁ s - g₂ s) (d s) s := fun s hs =>
    (h₁.2 s hs).sub (h₂.2 s hs)
  have hdb : ∀ s ∈ Icc 0 T, ‖d s‖ ≤ δ * s + C * D s := by
    intro s hs
    have hint : ∀ {k g : ℝ → ℂ}, Continuous k → IsResponse k₁ g ∨ IsResponse k₂ g →
        IntervalIntegrable (fun u => k (s - u) * g u) volume 0 s := by
      intro k g hk hg
      refine ContinuousOn.intervalIntegrable_of_Icc hs.1
        ((hk.comp (continuous_const.sub continuous_id)).continuousOn.mul fun u hu => ?_)
      rcases hg with hg | hg <;> exact (hg.2 u hu.1).continuousAt.continuousWithinAt
    have e : d s = -∫ u in (0 : ℝ)..s, ((k₁ (s - u) - k₂ (s - u)) * g₁ u + k₂ (s - u) * E u) := by
      have e1 : ∫ u in (0 : ℝ)..s, ((k₁ (s - u) - k₂ (s - u)) * g₁ u + k₂ (s - u) * E u) =
          ∫ u in (0 : ℝ)..s, (k₁ (s - u) * g₁ u - k₂ (s - u) * g₂ u) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le hs.1] at hu
        simp only [hEe u hu.1]
        ring
      rw [e1, intervalIntegral.integral_sub (hint hk₁ (Or.inl h₁)) (hint hk₂ (Or.inr h₂)), hd]
      ring
    rw [e, norm_neg]
    have hbc : Continuous fun u => δ + C * ‖E u‖ :=
      continuous_const.add (continuous_const.mul hEc.norm)
    refine (norm_integral_le_of_norm_le hs.1 (ae_of_all _ fun u hu => ?_)
      (hbc.intervalIntegrable 0 s)).trans_eq ?_
    · have hu' : s - u ∈ Icc 0 T := ⟨sub_nonneg.2 hu.2, by linarith [hu.1, hs.2]⟩
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact (mul_le_mul (hδ _ hu') (hb u ⟨hu.1.le, hu.2.trans hs.2⟩) (norm_nonneg _)
          hδ0).trans_eq (mul_one _)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC _ hu') (norm_nonneg _)
    · rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u => C * ‖E u‖).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
        smul_eq_mul, mul_comm s δ]
  have hdc : ContinuousOn d (Ici 0) :=
    (h₁.continuousOn_rate hk₁).sub (h₂.continuousOn_rate hk₂)
  have hnorm : ∀ s ∈ Icc 0 T, ‖E s‖ ≤ δ * T ^ 2 / 2 + C * T * D s := by
    intro s hs
    have hF := integral_eq_sub_of_hasDerivAt (fun u hu => hder u (by
      rw [uIcc_of_le hs.1] at hu; exact hu.1)) (ContinuousOn.intervalIntegrable_of_Icc hs.1
        (hdc.mono Icc_subset_Ici_self))
    rw [h₁.1, h₂.1, sub_self, sub_zero] at hF
    rw [hEe s hs.1, ← hF]
    have hbc : Continuous fun u => δ * u + C * D s := by fun_prop
    refine (norm_integral_le_of_norm_le hs.1 (ae_of_all _ fun u hu => ?_)
      (hbc.intervalIntegrable 0 s)).trans ?_
    · exact (hdb u ⟨hu.1.le, hu.2.trans hs.2⟩).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (hDmono u s hu.1.le hu.2) hC0) _)
    · rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun u : ℝ => δ * u).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, integral_id, sub_zero, smul_eq_mul]
      have h1 : s ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
      have h2 := mul_le_mul_of_nonneg_left h1 hδ0
      have h3 := mul_le_mul_of_nonneg_right hs.2 (mul_nonneg hC0 (hDnn s hs.1))
      nlinarith
  have hDderiv : ∀ x, HasDerivAt D ‖E x‖ x := fun x =>
    integral_hasDerivAt_right (hEc.norm.intervalIntegrable _ _)
      hEc.norm.stronglyMeasurable.stronglyMeasurableAtFilter hEc.norm.continuousAt
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le (f := D) (f' := fun x => ‖E x‖)
    (δ := 0) (K := C * T) (ε := δ * T ^ 2 / 2) (a := 0) (b := T)
    (fun x _ => (hDderiv x).continuousAt.continuousWithinAt)
    (fun x _ => (hDderiv x).hasDerivWithinAt) (by rw [hD]; simp) (fun x hx => by
      rw [norm_norm, Real.norm_of_nonneg (hDnn x hx.1)]
      linarith [hnorm x ⟨hx.1, hx.2.le⟩]) T ⟨hT, le_rfl⟩
  rw [Real.norm_of_nonneg (hDnn T hT), sub_zero] at hG
  have hfin := hnorm T ⟨hT, le_rfl⟩
  rw [hEe T hT] at hfin
  have hK0 : 0 ≤ C * T := mul_nonneg hC0 hT
  refine hfin.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hG hK0) _).trans_eq ?_)
  rw [show C * T ^ 2 = C * T * T by ring]
  generalize C * T = K
  rcases eq_or_ne K 0 with h0 | h0
  · rw [h0, zero_mul, zero_mul, Real.exp_zero, mul_one, add_zero]
  · rw [gronwallBound_of_K_ne_0 h0]
    field_simp
    ring

end Response

/-! ## Exchange of excitations with a finite bath -/

section Exchange

open Complex (I)
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

/-- The amplitude equations `i a' = ω₀ a + Σ_j g_j b_j`, `i b_j' = ω_j b_j + conj g_j a` of a mode
`a` that exchanges excitations with bath modes `b_j`. -/
structure IsAmplitude (ω₀ : ℝ) (ω : ι → ℝ) (g : ι → ℂ) (a : ℝ → ℂ) (b : ℝ → ι → ℂ) : Prop where
  mode : ∀ t, HasDerivAt a (-(I * (ω₀ * a t + ∑ j, g j * b t j))) t
  bath : ∀ t j, HasDerivAt (fun s => b s j) (-(I * (ω j * b t j + conj (g j) * a t))) t

/-- **Solutions exist** for every finite set of bath modes and all initial amplitudes. -/
theorem exists_isAmplitude (ω₀ : ℝ) (ω : ι → ℝ) (g : ι → ℂ) (a₀ : ℂ) (b₀ : ι → ℂ) :
    ∃ a b, IsAmplitude ω₀ ω g a b ∧ a 0 = a₀ ∧ b 0 = b₀ := by
  let A₀ : (ℂ × (ι → ℂ)) →ₗ[ℂ] (ℂ × (ι → ℂ)) :=
    { toFun := fun x => (-(I * (ω₀ * x.1 + ∑ j, g j * x.2 j)),
        fun j => -(I * (ω j * x.2 j + conj (g j) * x.1)))
      map_add' := fun x y => by
        refine Prod.ext ?_ (funext fun j => ?_)
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
          ring
      map_smul' := fun c x => by
        have h : ∑ j, g j * (c * x.2 j) = c * ∑ j, g j * x.2 j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        refine Prod.ext ?_ (funext fun j => ?_)
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h]
          ring
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
  let A : (ℂ × (ι → ℂ)) →L[ℂ] (ℂ × (ι → ℂ)) := A₀.toContinuousLinearMap
  let x : ℝ → ℂ × (ι → ℂ) := fun t => NormedSpace.exp (t • A) (a₀, b₀)
  have hx : ∀ t, HasDerivAt x (A (x t)) t := fun t =>
    ((ContinuousLinearMap.apply ℂ (ℂ × (ι → ℂ)) (a₀, b₀)).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t)
  have hx0 : x 0 = (a₀, b₀) := by
    have hA : (0 : ℝ) • A = 0 := ContinuousLinearMap.ext fun v => zero_smul ℝ (A v)
    change NormedSpace.exp ((0 : ℝ) • A) (a₀, b₀) = (a₀, b₀)
    rw [hA, NormedSpace.exp_zero]
    rfl
  refine ⟨fun t => (x t).1, fun t => (x t).2, ⟨fun t => ?_, fun t j => ?_⟩, ?_, ?_⟩
  · exact ((ContinuousLinearMap.fst ℂ ℂ (ι → ℂ)).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt t (hx t)
  · exact (((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℂ ℂ (ι → ℂ))).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt t (hx t)
  · simp only [hx0]
  · simp only [hx0]

variable {ω₀ : ℝ} {ω : ι → ℝ} {g : ι → ℂ} {a : ℝ → ℂ} {b : ℝ → ι → ℂ}

/-- **The number of excitations** `|a|² + Σ_j |b_j|²` is conserved. -/
theorem IsAmplitude.excitation_eq (h : IsAmplitude ω₀ ω g a b) (t : ℝ) :
    ‖a t‖ ^ 2 + ∑ j, ‖b t j‖ ^ 2 = ‖a 0‖ ^ 2 + ∑ j, ‖b 0 j‖ ^ 2 := by
  have hd : ∀ t, HasDerivAt (fun t => ‖a t‖ ^ 2 + ∑ j, ‖b t j‖ ^ 2) 0 t := by
    intro t
    have ha : HasDerivAt (fun t => ‖a t‖ ^ 2) (2 * ((∑ j, g j * b t j) * conj (a t)).im) t := by
      refine (h.mode t).norm_sq.congr_deriv ?_
      generalize ∑ j, g j * b t j = S
      rw [Complex.inner]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.add_re,
        Complex.add_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hb : ∀ j ∈ Finset.univ, HasDerivAt (fun t => ‖b t j‖ ^ 2)
        (-(2 * (g j * b t j * conj (a t)).im)) t := by
      intro j _
      refine (h.bath t j).norm_sq.congr_deriv ?_
      rw [Complex.inner]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.add_re,
        Complex.add_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    refine (ha.add (HasDerivAt.fun_sum hb)).congr_deriv ?_
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_mul, Complex.im_sum, add_neg_cancel]
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0

lemma IsAmplitude.continuous_mode (h : IsAmplitude ω₀ ω g a b) : Continuous a :=
  continuous_iff_continuousAt.2 fun t => (h.mode t).continuousAt

/-- **One bath mode eliminated** by variation of constants:
`b_j(t) = exp(-i ω_j t) b_j(0) - i conj g_j ∫₀ᵗ exp(-i ω_j (t - s)) a(s) ds`. -/
theorem IsAmplitude.bath_eq (h : IsAmplitude ω₀ ω g a b) (t : ℝ) (j : ι) :
    b t j = Complex.exp (-(I * (ω j * t))) * b 0 j -
      I * conj (g j) * ∫ s in (0 : ℝ)..t, Complex.exp (-(I * (ω j * ((t - s : ℝ) : ℂ)))) * a s := by
  have ha := h.continuous_mode
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt
      (fun s : ℝ => Complex.exp (-(I * (ω j * ((t - s : ℝ) : ℂ)))) * b s j)
      (-(I * conj (g j)) * (Complex.exp (-(I * (ω j * ((t - s : ℝ) : ℂ)))) * a s)) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => -(I * (ω j * ((t - s : ℝ) : ℂ)))) (I * ω j) s := by
      refine ((((((hasDerivAt_id s).const_sub t).ofReal_comp).const_mul (ω j : ℂ)).const_mul
        I).neg).congr_deriv ?_
      simp
    refine (h1.cexp.mul (h.bath s j)).congr_deriv ?_
    ring
  have hc : Continuous fun s : ℝ =>
      -(I * conj (g j)) * (Complex.exp (-(I * (ω j * ((t - s : ℝ) : ℂ)))) * a s) := by fun_prop
  have hF := integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hF
  simp only [sub_self, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul,
    sub_zero] at hF
  linear_combination -hF

/-- The memory kernel `K(t) = Σ_j |g_j|² exp(-i ω_j t)`. -/
def exchangeKernel (ω : ι → ℝ) (g : ι → ℂ) (t : ℝ) : ℂ :=
  ∑ j, ((‖g j‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(I * (ω j * t)))

lemma continuous_exchangeKernel (ω : ι → ℝ) (g : ι → ℂ) : Continuous (exchangeKernel ω g) := by
  unfold exchangeKernel
  fun_prop

/-- **The bath eliminated**: `a'(t) = -i ω₀ a(t) - ∫₀ᵗ K(t - s) a(s) ds + F(t)` with the driving
term `F(t) = -i Σ_j g_j exp(-i ω_j t) b_j(0)` of the free bath. -/
theorem IsAmplitude.hasDerivAt_mode (h : IsAmplitude ω₀ ω g a b) (t : ℝ) :
    HasDerivAt a (-(I * (ω₀ * a t)) - (∫ s in (0 : ℝ)..t, exchangeKernel ω g (t - s) * a s) +
      -(I * ∑ j, g j * (Complex.exp (-(I * (ω j * t))) * b 0 j))) t := by
  have ha := h.continuous_mode
  refine (h.mode t).congr_deriv ?_
  have hI : ∫ s in (0 : ℝ)..t, exchangeKernel ω g (t - s) * a s = ∑ j, ((‖g j‖ ^ 2 : ℝ) : ℂ) *
      ∫ s in (0 : ℝ)..t, Complex.exp (-(I * (ω j * ((t - s : ℝ) : ℂ)))) * a s := by
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum fun j _ =>
      (by fun_prop : Continuous fun s : ℝ => ((‖g j‖ ^ 2 : ℝ) : ℂ) *
        (Complex.exp (-(I * (ω j * ((t - s : ℝ) : ℂ)))) * a s)).intervalIntegrable _ _]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [exchangeKernel, Finset.sum_mul, mul_assoc]
  have hS : ∑ j, g j * b t j = ∑ j, g j * (Complex.exp (-(I * (ω j * t))) * b 0 j) -
      I * ∑ j, ((‖g j‖ ^ 2 : ℝ) : ℂ) *
        ∫ s in (0 : ℝ)..t, Complex.exp (-(I * (ω j * ((t - s : ℝ) : ℂ)))) * a s := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : ((‖g j‖ ^ 2 : ℝ) : ℂ) = g j * conj (g j) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h.bath_eq t j, h2]
    ring
  rw [hI, hS]
  linear_combination (∑ j, ((‖g j‖ ^ 2 : ℝ) : ℂ) *
    ∫ s in (0 : ℝ)..t, Complex.exp (-(I * (ω j * ((t - s : ℝ) : ℂ)))) * a s) * Complex.I_sq

/-- The memory kernel in the frame that rotates at the frequency `ω₀` of the mode. -/
def rotatedKernel (ω₀ : ℝ) (ω : ι → ℝ) (g : ι → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (I * (ω₀ * t)) * exchangeKernel ω g t

lemma continuous_rotatedKernel (ω₀ : ℝ) (ω : ι → ℝ) (g : ι → ℂ) :
    Continuous (rotatedKernel ω₀ ω g) := by
  have := continuous_exchangeKernel ω g
  unfold rotatedKernel
  fun_prop

/-- From an empty bath, the amplitude of the mode in the rotating frame solves the homogeneous
memory equation. -/
theorem IsAmplitude.isResponse (h : IsAmplitude ω₀ ω g a b) (ha0 : a 0 = 1) (hb0 : b 0 = 0) :
    IsResponse (rotatedKernel ω₀ ω g) fun t => Complex.exp (I * (ω₀ * t)) * a t := by
  refine ⟨by simp [ha0], fun t _ => ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => I * (ω₀ * (t : ℂ))) (I * ω₀) t := by
    refine (((hasDerivAt_id t).ofReal_comp.const_mul (ω₀ : ℂ)).const_mul I).congr_deriv ?_
    simp
  refine (h1.cexp.mul (h.hasDerivAt_mode t)).congr_deriv ?_
  have hI : ∫ s in (0 : ℝ)..t, rotatedKernel ω₀ ω g (t - s) * (Complex.exp (I * (ω₀ * s)) * a s) =
      Complex.exp (I * (ω₀ * t)) * ∫ s in (0 : ℝ)..t, exchangeKernel ω g (t - s) * a s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have h2 : Complex.exp (I * (ω₀ * t)) =
        Complex.exp (I * (ω₀ * ((t - s : ℝ) : ℂ))) * Complex.exp (I * (ω₀ * s)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [rotatedKernel]
    rw [h2]
    ring
  rw [hI, hb0]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero]
  ring

lemma IsAmplitude.norm_rotated_le (h : IsAmplitude ω₀ ω g a b) (ha0 : a 0 = 1) (hb0 : b 0 = 0)
    (t : ℝ) : ‖Complex.exp (I * (ω₀ * t)) * a t‖ ≤ 1 := by
  have h1 := h.excitation_eq t
  simp only [ha0, hb0, Pi.zero_apply, norm_zero, norm_one] at h1
  have h2 : 0 ≤ ∑ j, ‖b t j‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have h3 : ‖Complex.exp (I * (ω₀ * t))‖ = 1 := by
    rw [mul_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, h3, one_mul]
  refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
    one_pow, add_zero] at h1
  linarith

/-- **Memoryless approximation for every finite bath.** A mode that starts with unit amplitude and
couples to an empty bath with any frequencies and couplings obeys, in the rotating frame,
`|e^{i ω₀ t} a(t) - exp(-Γ t)| ≤ ∫₀ᵗ |R| (1 + t ∫₀ᵗ |k|)` for every rate `Γ` with `Re Γ ≥ 0`, where
`k(t) = Σ_j |g_j|² exp(-i (ω_j - ω₀) t)` and `R = Γ - ∫ k`. -/
theorem IsAmplitude.norm_sub_exp_le (h : IsAmplitude ω₀ ω g a b) (ha0 : a 0 = 1) (hb0 : b 0 = 0)
    {Γ : ℂ} (hΓ : 0 ≤ Γ.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (I * (ω₀ * t)) * a t - Complex.exp (-(Γ * t))‖ ≤
      (∫ s in (0 : ℝ)..t, ‖residual Γ (rotatedKernel ω₀ ω g) s‖) *
        (1 + t * ∫ s in (0 : ℝ)..t, ‖rotatedKernel ω₀ ω g s‖) :=
  norm_memory_sub_exp_le (continuous_rotatedKernel ω₀ ω g) hΓ (h.isResponse ha0 hb0) ht
    fun s _ => h.norm_rotated_le ha0 hb0 s

/-! ### Equally spaced modes on a flat band -/

open FiniteBand

/-- The frequencies `ω₀ - W + (2W/n) j`, `j < n`, equally spaced on the band of half width `W`. -/
def flatFreq (ω₀ W : ℝ) (n : ℕ) (j : Fin n) : ℝ := ω₀ + (-W + 2 * W / n * (j : ℕ))

/-- The couplings `√(2γW/(πn))`, which spread the spectral density `γ/π` over the band. Here `γ` is
the decay rate of the amplitude; the number of excitations `|a|²` decays at the rate `2γ`. -/
def flatCoupling (γ W : ℝ) (n : ℕ) (_ : Fin n) : ℂ := ((√(2 * γ * W / (Real.pi * n)) : ℝ) : ℂ)

lemma norm_phase_sub_le (t x y : ℝ) : ‖phase t x - phase t y‖ ≤ |x - y| * |t| := by
  have e : phase t x - phase t y =
      phase t y * (Complex.exp (I * ((-((x - y) * t) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, phase, phase, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, norm_phase, one_mul, ← abs_mul, ← abs_neg, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma rotatedKernel_flat {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) (ω₀ : ℝ) (n : ℕ) (t : ℝ) :
    rotatedKernel ω₀ (flatFreq ω₀ W n) (flatCoupling γ W n) t =
      ∑ j ∈ Finset.range n, ((2 * W / n : ℝ) : ℂ) *
        (((γ / Real.pi : ℝ) : ℂ) * phase t (-W + 2 * W / n * (j : ℕ))) := by
  have hpi := Real.pi_pos
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => ((2 * W / n : ℝ) : ℂ) *
    (((γ / Real.pi : ℝ) : ℂ) * phase t (-W + 2 * W / n * (j : ℕ)))) n, rotatedKernel,
    exchangeKernel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ‖flatCoupling γ W n j‖ ^ 2 = 2 * W / n * (γ / Real.pi) := by
    rw [flatCoupling, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
    ring
  have h2 : Complex.exp (I * (ω₀ * t)) * Complex.exp (-(I * (flatFreq ω₀ W n j * t))) =
      phase t (-W + 2 * W / n * (j : ℕ)) := by
    rw [← Complex.exp_add, phase, flatFreq]
    congr 1
    push_cast
    ring
  rw [h1, mul_left_comm, h2, Complex.ofReal_mul, mul_assoc]

/-- **The kernel of `n` equally spaced modes** differs from the kernel `(2γ/π) sin(Wt)/t` of the
flat band by at most `4 γ W² t / (π n)`. -/
theorem norm_flatKernel_sub_le {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) (ω₀ : ℝ) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖rotatedKernel ω₀ (flatFreq ω₀ W n) (flatCoupling γ W n) t - (memoryKernel γ W t : ℂ)‖ ≤
      4 * γ * W ^ 2 / (Real.pi * n) * t := by
  have hpi := Real.pi_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set w : ℝ := 2 * W / n with hw
  have hw0 : 0 < w := by positivity
  set x : ℕ → ℝ := fun j => -W + w * j with hx
  have hstep : ∀ j, x (j + 1) - x j = w := fun j => by
    rw [hx]
    push_cast
    ring
  set f : ℝ → ℂ := fun y => ((γ / Real.pi : ℝ) : ℂ) * phase t y with hf
  have hfc : Continuous f := continuous_const.mul (continuous_phase t)
  have hK : (memoryKernel γ W t : ℂ) = ∑ j ∈ Finset.range n, ∫ y in x j..x (j + 1), f y := by
    rw [sum_integral_adjacent_intervals fun j _ => hfc.intervalIntegrable _ _,
      memoryKernel_eq_fourier hW, ← intervalIntegral.integral_of_le (by linarith)]
    have h0 : x 0 = -W := by rw [hx]; simp
    have h1 : x n = W := by
      rw [hx, hw]
      field_simp
      ring
    rw [h0, h1]
  rw [rotatedKernel_flat hγ hW, hK, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range n, ‖((w : ℝ) : ℂ) * (((γ / Real.pi : ℝ) : ℂ) *
      phase t (-W + w * (j : ℕ))) - ∫ y in x j..x (j + 1), f y‖ ≤ γ / Real.pi * (w * t) * w := by
    intro j _
    have e : ((w : ℝ) : ℂ) * (((γ / Real.pi : ℝ) : ℂ) * phase t (-W + w * (j : ℕ))) =
        ∫ _ in x j..x (j + 1), f (x j) := by
      rw [intervalIntegral.integral_const, hstep, Complex.real_smul]
    rw [e, ← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hfc.intervalIntegrable _ _)]
    have hle : x j ≤ x (j + 1) := by linarith [hstep j]
    refine (norm_integral_le_of_norm_le_const (C := γ / Real.pi * (w * t)) fun y hy => ?_).trans_eq
      (by rw [hstep, abs_of_pos hw0])
    rw [uIoc_of_le hle] at hy
    rw [hf]
    simp only
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_phase_sub_le t _ _).trans ?_) (by positivity)
    rw [abs_of_nonneg ht]
    refine mul_le_mul_of_nonneg_right ?_ ht
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.1])]
    linarith [hy.2, hstep j]
  refine (norm_sum_le_of_le _ hterm).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hw]
  field_simp
  ring

/-- **Exponential decay from a finite Hamiltonian system, with an explicit error.** A mode of
frequency `ω₀` starts with unit amplitude and couples to `n` empty bath modes, equally spaced on
`[ω₀ - W, ω₀ + W)` with the couplings `√(2γW/(πn))`. In the rotating frame its amplitude differs
from `exp(-γ t)` by at most `(4/π) γ/W + (2γW² t³/(πn)) exp(2γW t²/π)`.

The first term is the error of the memoryless approximation for the continuous band, uniform in time
(`FiniteBand.norm_cavityResponse_sub_exp_le`). The second is the error of the finite number of
modes. It is not uniform in time: a finite bath returns the excitation. Its exponential factor comes
from a general growth estimate, so the bound needs a very large `n` once `γ W t²` is large; it does
not say that so many modes are necessary. For positive bath
frequencies take `W < ω₀`. This is not needed for the estimate. -/
theorem norm_flatBath_sub_exp_le {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) {n : ℕ} (hn : 0 < n)
    {a : ℝ → ℂ} {b : ℝ → Fin n → ℂ}
    (h : IsAmplitude ω₀ (flatFreq ω₀ W n) (flatCoupling γ W n) a b) (ha0 : a 0 = 1)
    (hb0 : b 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (I * (ω₀ * t)) * a t - ((Real.exp (-(γ * t)) : ℝ) : ℂ)‖ ≤
      4 / Real.pi * (γ / W) +
        2 * γ * W ^ 2 * t ^ 3 / (Real.pi * n) * Real.exp (2 * γ * W / Real.pi * t ^ 2) := by
  have hpi := Real.pi_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcav : IsResponse (fun t => (memoryKernel γ W t : ℂ)) (cavityResponse γ W) :=
    ⟨cavityResponse_zero hγ hW, fun s hs => hasDerivAt_cavityResponse hγ hW hs⟩
  have h1 := norm_memory_sub_memory_le (continuous_rotatedKernel _ _ _)
    (Complex.continuous_ofReal.comp (continuous_memoryKernel γ W)) (h.isResponse ha0 hb0) hcav
    (δ := 4 * γ * W ^ 2 / (Real.pi * n) * t) (C := 2 * γ * W / Real.pi) ht
    (fun s _ => h.norm_rotated_le ha0 hb0 s)
    (fun s hs => (norm_flatKernel_sub_le hγ hW ω₀ hn hs.1).trans
      (mul_le_mul_of_nonneg_left hs.2 (by positivity)))
    (fun s _ => by
      simp only [Function.comp, Complex.norm_real, Real.norm_eq_abs]
      exact abs_memoryKernel_le hγ hW s)
  have h2 := norm_cavityResponse_sub_exp_le hγ hW t
  rw [abs_of_nonneg ht] at h2
  have e : 4 * γ * W ^ 2 / (Real.pi * n) * t * t ^ 2 / 2 =
      2 * γ * W ^ 2 * t ^ 3 / (Real.pi * n) := by
    field_simp
    ring
  rw [e] at h1
  have h3 := norm_sub_le_norm_sub_add_norm_sub (Complex.exp (I * (ω₀ * t)) * a t)
    (cavityResponse γ W t) ((Real.exp (-(γ * t)) : ℝ) : ℂ)
  linarith

/-- **Enough modes suffice.** For every time `T` and tolerance `ε > 0` there is a number `N` such
that for every equally spaced bath of at least `N` modes, every motion that starts with unit
amplitude and an empty bath follows `exp(-γ t)` within `(4/π) γ/W + ε` on `[0, T]`. Such motions
exist for every `n` by `exists_isAmplitude`. -/
theorem exists_modes_markov {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) (ω₀ T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (a : ℝ → ℂ) (b : ℝ → Fin n → ℂ),
      IsAmplitude ω₀ (flatFreq ω₀ W n) (flatCoupling γ W n) a b → a 0 = 1 → b 0 = 0 →
        ∀ t ∈ Icc 0 T, ‖Complex.exp (I * (ω₀ * t)) * a t - ((Real.exp (-(γ * t)) : ℝ) : ℂ)‖ ≤
          4 / Real.pi * (γ / W) + ε := by
  have hpi := Real.pi_pos
  have hlim : Tendsto (fun n : ℕ => 2 * γ * W ^ 2 * T ^ 3 / (Real.pi * n) *
      Real.exp (2 * γ * W / Real.pi * T ^ 2)) atTop (𝓝 0) := by
    have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hpi).const_div_atTop
      (2 * γ * W ^ 2 * T ^ 3) |>.mul_const (Real.exp (2 * γ * W / Real.pi * T ^ 2))
    rwa [zero_mul] at h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_lt_const hε)
  refine ⟨N + 1, fun n hn a b h ha0 hb0 t ht => ?_⟩
  have hn0 : 0 < n := by omega
  refine (norm_flatBath_sub_exp_le hγ hW hn0 h ha0 hb0 ht.1).trans (add_le_add_right ?_ _)
  refine le_trans ?_ (hN n (by omega)).le
  have h0 := ht.1
  have h1 := ht.2
  have hT := h0.trans h1
  gcongr

end Exchange

end SKEFTHawking.OscillatorBath
