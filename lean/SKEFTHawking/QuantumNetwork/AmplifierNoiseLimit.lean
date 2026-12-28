import SKEFTHawking.QuantumNetwork.QuantumFDTFloor
import Physlib.QuantumMechanics.HarmonicOscillator.Eigenstates

/-!
# The quantum limit on the noise of a linear amplifier

A linear phase-preserving amplifier has the output mode `b = g a + F`. Here `a` is the signal
mode, `G = |g|²` is the power gain and `F` acts on modes that commute with the signal. Both `a`
and `b` have the bosonic commutator. This fixes `[F, F†] = 1 - G`, and the symmetrized variance of
`F` is then at least `|1 - G| / 2` in every pure state. Divided by the gain it is the
Haus–Caves limit `|1 - 1/G| / 2` on the added noise, in quanta referred to the input (Caves,
Phys. Rev. D 26, 1817 (1982)).

* `half_abs_le_noiseQuanta`: the limit at the output.
* `added_noise_ge_haus_caves`: the limit referred to the input.
* `outputQuanta_eq`: the output variance is `G` times the signal's plus that of `F`, if the two
  are uncorrelated.
* `idealAmplifier`: a parametric amplifier with one idler, on two modes of the PhysLib harmonic
  oscillator. In the vacuum it attains the limit at every gain `G ≥ 1`
  (`idealAmplifier_addedQuanta`).
* `not_half_le_idealAmplifier_addedQuanta`: in the vacuum its added noise is less than half a
  quantum at every finite gain, so the high-gain form of the limit does not hold for it.
* `fdt_noise_floor_amplifier_gain`: the noise floor of an amplifier of gain `G`, with the limit
  derived.

The operators act on a common invariant domain, with the daggers as formal adjoints. States are
unit vectors of the domain. Mixed states are not treated. The mode relation, its commutators and
the independence of `F` from the signal are the definition of the amplifier. Phase-conjugating
amplifiers are not covered, and the noise itself may depend on the phase.
-/

namespace SKEFTHawking.QuantumNetwork

open scoped InnerProductSpace
open SKEFTHawking.GrapheneNoiseFormula

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Symmetrized variance `⟨{A - ⟨A⟩, (A - ⟨A⟩)†}⟩ / 2` of an operator with formal adjoint `Ad`, in
the state `ψ`. -/
def symVariance (A Ad : Module.End ℂ V) (ψ : V) : ℝ :=
  (‖A ψ - ⟪ψ, A ψ⟫_ℂ • ψ‖ ^ 2 + ‖Ad ψ - ⟪ψ, Ad ψ⟫_ℂ • ψ‖ ^ 2) / 2

/-- A linear phase-preserving amplifier. The output mode is `g a + F`. -/
structure LinearAmplifier (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  /-- Amplitude gain. -/
  g : ℂ
  /-- Signal annihilator. -/
  a : Module.End ℂ V
  /-- Signal creator. -/
  ad : Module.End ℂ V
  /-- Noise operator. -/
  F : Module.End ℂ V
  /-- Formal adjoint of the noise operator. -/
  Fd : Module.End ℂ V
  a_adjoint : ∀ x y, ⟪a x, y⟫_ℂ = ⟪x, ad y⟫_ℂ
  F_adjoint : ∀ x y, ⟪F x, y⟫_ℂ = ⟪x, Fd y⟫_ℂ
  /-- The signal is a bosonic mode. -/
  signal_comm : a * ad - ad * a = 1
  /-- The noise operator commutes with the signal annihilator. -/
  F_comm_a : F * a = a * F
  /-- The noise operator commutes with the signal creator. -/
  F_comm_ad : F * ad = ad * F
  /-- The output is a bosonic mode. -/
  output_comm : (g • a + F) * (star g • ad + Fd) - (star g • ad + Fd) * (g • a + F) = 1

namespace LinearAmplifier

variable (A : LinearAmplifier V)

/-- Power gain `|g|²`. -/
def gain : ℝ := Complex.normSq A.g

/-- Annihilator of the output mode. -/
def b : Module.End ℂ V := A.g • A.a + A.F

/-- Creator of the output mode. -/
def bd : Module.End ℂ V := star A.g • A.ad + A.Fd

/-- Symmetrized noise that `F` contributes at the output, in quanta. -/
def noiseQuanta (ψ : V) : ℝ := symVariance A.F A.Fd ψ

/-- Added noise in quanta, referred to the input. It is meaningful for nonzero gain. At gain zero
the division returns zero. -/
def addedQuanta (ψ : V) : ℝ := A.noiseQuanta ψ / A.gain

/-- The adjoint of the noise operator commutes with the signal annihilator. -/
theorem a_comm_Fd : A.a * A.Fd = A.Fd * A.a := by
  ext x
  refine ext_inner_left ℂ fun y => ?_
  have hF := LinearMap.congr_fun A.F_comm_ad y
  simp only [mul_apply_eq_comp] at hF ⊢
  rw [← inner_conj_symm, A.a_adjoint, inner_conj_symm, ← A.F_adjoint, hF, ← inner_conj_symm,
    ← A.a_adjoint, inner_conj_symm, A.F_adjoint]

/-- The commutator of the noise operator is fixed by the gain. -/
theorem noise_comm : A.F * A.Fd - A.Fd * A.F = ((1 - A.gain : ℝ) : ℂ) • (1 : Module.End ℂ V) := by
  have h := A.output_comm
  have e : (A.g • A.a + A.F) * (star A.g • A.ad + A.Fd) -
      (star A.g • A.ad + A.Fd) * (A.g • A.a + A.F) =
      (A.g * star A.g) • (A.a * A.ad - A.ad * A.a) + A.g • (A.a * A.Fd - A.Fd * A.a) +
        star A.g • (A.F * A.ad - A.ad * A.F) + (A.F * A.Fd - A.Fd * A.F) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  rw [e, A.signal_comm, A.F_comm_ad, A.a_comm_Fd, sub_self, sub_self, smul_zero, smul_zero,
    add_zero, add_zero] at h
  have hg : A.g * star A.g = ((A.gain : ℝ) : ℂ) := Complex.mul_conj A.g
  rw [hg] at h
  rw [eq_sub_of_add_eq' h]
  push_cast
  rw [sub_smul, one_smul]

end LinearAmplifier

/-- The variance of an operator as its second moment less the square of its mean. -/
theorem norm_sub_mean_sq {ψ : V} (hψ : ‖ψ‖ = 1) (x : V) :
    ‖x - ⟪ψ, x⟫_ℂ • ψ‖ ^ 2 = ‖x‖ ^ 2 - ‖⟪ψ, x⟫_ℂ‖ ^ 2 := by
  have h := @norm_sub_sq ℂ V _ _ _ x (⟪ψ, x⟫_ℂ • ψ)
  rw [h, inner_smul_right, norm_smul, hψ, mul_one, ← inner_conj_symm x ψ, Complex.mul_conj]
  simp only [RCLike.re_to_complex, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  ring

/-- The two halves of the symmetrized variance differ by the mean of the commutator. -/
theorem variance_sub_variance {A Ad : Module.End ℂ V} (hA : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, Ad y⟫_ℂ)
    {c : ℝ} (hc : A * Ad - Ad * A = (c : ℂ) • (1 : Module.End ℂ V)) {ψ : V} (hψ : ‖ψ‖ = 1) :
    ‖Ad ψ - ⟪ψ, Ad ψ⟫_ℂ • ψ‖ ^ 2 - ‖A ψ - ⟪ψ, A ψ⟫_ℂ • ψ‖ ^ 2 = c := by
  have hA' : ∀ x y, ⟪Ad x, y⟫_ℂ = ⟪x, A y⟫_ℂ := fun x y => by
    rw [← inner_conj_symm, ← hA, inner_conj_symm]
  have hm : ‖⟪ψ, Ad ψ⟫_ℂ‖ = ‖⟪ψ, A ψ⟫_ℂ‖ := by rw [← hA, norm_inner_symm]
  have h1 : ((‖Ad ψ‖ ^ 2 : ℝ) : ℂ) = ⟪ψ, (A * Ad) ψ⟫_ℂ := by
    rw [mul_apply_eq_comp, ← hA', inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 : ((‖A ψ‖ ^ 2 : ℝ) : ℂ) = ⟪ψ, (Ad * A) ψ⟫_ℂ := by
    rw [mul_apply_eq_comp, ← hA, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h3 : ((‖Ad ψ‖ ^ 2 - ‖A ψ‖ ^ 2 : ℝ) : ℂ) = (c : ℂ) := by
    rw [Complex.ofReal_sub, h1, h2, ← inner_sub_right, ← LinearMap.sub_apply, hc,
      LinearMap.smul_apply, one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
    simp
  have h4 := Complex.ofReal_injective h3
  rw [norm_sub_mean_sq hψ, norm_sub_mean_sq hψ, hm]
  linarith

namespace LinearAmplifier

variable (A : LinearAmplifier V)

/-- **Noise limit at the output.** The symmetrized variance of the noise operator is at least
`|1 - G| / 2` in every pure state. -/
theorem half_abs_le_noiseQuanta {ψ : V} (hψ : ‖ψ‖ = 1) :
    |1 - A.gain| / 2 ≤ A.noiseQuanta ψ := by
  have h := variance_sub_variance A.F_adjoint A.noise_comm hψ
  unfold noiseQuanta symVariance
  have h1 := sq_nonneg ‖A.F ψ - ⟪ψ, A.F ψ⟫_ℂ • ψ‖
  have h2 := sq_nonneg ‖A.Fd ψ - ⟪ψ, A.Fd ψ⟫_ℂ • ψ‖
  have h3 : |1 - A.gain| ≤ ‖A.F ψ - ⟪ψ, A.F ψ⟫_ℂ • ψ‖ ^ 2 +
      ‖A.Fd ψ - ⟪ψ, A.Fd ψ⟫_ℂ • ψ‖ ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- **Haus–Caves limit.** At nonzero gain, the added noise referred to the input is at least
`|1 - 1/G| / 2` quanta in every pure state. -/
theorem added_noise_ge_haus_caves (hG : 0 < A.gain) {ψ : V} (hψ : ‖ψ‖ = 1) :
    |1 - 1 / A.gain| / 2 ≤ A.addedQuanta ψ := by
  have h : |1 - 1 / A.gain| / 2 = |1 - A.gain| / 2 / A.gain := by
    rw [one_sub_div hG.ne', abs_div, abs_of_pos hG, abs_sub_comm]
    ring
  rw [h]
  exact div_le_div_of_nonneg_right (A.half_abs_le_noiseQuanta hψ) hG.le

/-- In a pure state, if the fluctuations of the signal and of the noise operator are uncorrelated,
the output variance is the amplified signal variance plus the noise. -/
theorem outputQuanta_eq (ψ : V)
    (h : ⟪A.a ψ - ⟪ψ, A.a ψ⟫_ℂ • ψ, A.F ψ - ⟪ψ, A.F ψ⟫_ℂ • ψ⟫_ℂ = 0) (hψ : ‖ψ‖ = 1) :
    symVariance A.b A.bd ψ = A.gain * symVariance A.a A.ad ψ + A.noiseQuanta ψ := by
  have key : ∀ (c : ℂ) (x y : V), ⟪x - ⟪ψ, x⟫_ℂ • ψ, y - ⟪ψ, y⟫_ℂ • ψ⟫_ℂ = 0 →
      ‖(c • x + y) - ⟪ψ, c • x + y⟫_ℂ • ψ‖ ^ 2 =
        Complex.normSq c * ‖x - ⟪ψ, x⟫_ℂ • ψ‖ ^ 2 + ‖y - ⟪ψ, y⟫_ℂ • ψ‖ ^ 2 := by
    intro c x y hxy
    have e : (c • x + y) - ⟪ψ, c • x + y⟫_ℂ • ψ =
        c • (x - ⟪ψ, x⟫_ℂ • ψ) + (y - ⟪ψ, y⟫_ℂ • ψ) := by
      rw [inner_add_right, inner_smul_right]
      module
    rw [e, @norm_add_sq ℂ, inner_smul_left, hxy, norm_smul, mul_pow, Complex.normSq_eq_norm_sq]
    simp
  have cov : ∀ x y : V, ⟪x - ⟪ψ, x⟫_ℂ • ψ, y - ⟪ψ, y⟫_ℂ • ψ⟫_ℂ =
      ⟪x, y⟫_ℂ - ⟪x, ψ⟫_ℂ * ⟪ψ, y⟫_ℂ := by
    intro x y
    have hn : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hn,
      inner_conj_symm]
    ring
  have h' : ⟪A.ad ψ - ⟪ψ, A.ad ψ⟫_ℂ • ψ, A.Fd ψ - ⟪ψ, A.Fd ψ⟫_ℂ • ψ⟫_ℂ = 0 := by
    have hc := LinearMap.congr_fun A.a_comm_Fd ψ
    simp only [mul_apply_eq_comp] at hc
    have e1 : ⟪A.ad ψ, A.Fd ψ⟫_ℂ = ⟪A.F ψ, A.a ψ⟫_ℂ := by
      rw [← inner_conj_symm (A.ad ψ), ← A.a_adjoint, inner_conj_symm, hc, ← A.F_adjoint]
    have e2 : ⟪A.ad ψ, ψ⟫_ℂ = ⟪ψ, A.a ψ⟫_ℂ := by
      rw [← inner_conj_symm, ← A.a_adjoint, inner_conj_symm]
    rw [cov, e1, e2, ← A.F_adjoint, mul_comm, ← cov, ← inner_conj_symm, h, map_zero]
  have k1 := key A.g (A.a ψ) (A.F ψ) h
  have k2 := key (star A.g) (A.ad ψ) (A.Fd ψ) h'
  rw [show Complex.normSq (star A.g) = Complex.normSq A.g from Complex.normSq_conj _] at k2
  unfold symVariance noiseQuanta symVariance gain b bd
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  rw [k1, k2]
  ring

end LinearAmplifier

/-! ## An amplifier that attains the limit -/

section Ideal

open QuantumMechanics QuantumMechanics.HarmonicOscillator SpaceDHilbertSpace MeasureTheory

variable {d : ℕ} (Q : HarmonicOscillator d)

/-- An operator on Schwartz functions, carried to the dense subspace of `L²` that they span. -/
def onSchwartz (T : SchwartzMap (Space d) ℂ →L[ℂ] SchwartzMap (Space d) ℂ) :
    Module.End ℂ (SchwartzSubmodule d) :=
  (schwartzEquiv (volume : Measure (Space d))).toLinearMap ∘ₗ T.toLinearMap ∘ₗ
    (schwartzEquiv (volume : Measure (Space d))).symm.toLinearMap

theorem onSchwartz_mul (S T : SchwartzMap (Space d) ℂ →L[ℂ] SchwartzMap (Space d) ℂ) :
    onSchwartz S * onSchwartz T = onSchwartz (S ∘L T) := by
  ext x
  simp [onSchwartz]

theorem onSchwartz_comm (S T : SchwartzMap (Space d) ℂ →L[ℂ] SchwartzMap (Space d) ℂ) :
    onSchwartz S * onSchwartz T - onSchwartz T * onSchwartz S = onSchwartz ⁅S, T⁆ := by
  rw [onSchwartz_mul, onSchwartz_mul]
  ext x
  simp [onSchwartz, Ring.lie_def]

theorem onSchwartz_lowering_adjoint (i : Fin d) (x y : SchwartzSubmodule d) :
    ⟪onSchwartz (Q.loweringCLM i) x, y⟫_ℂ = ⟪x, onSchwartz (Q.raisingCLM i) y⟫_ℂ := by
  have h := Q.loweringCLM_inner i ((schwartzEquiv volume).symm x) ((schwartzEquiv volume).symm y)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
  exact h

theorem onSchwartz_raising_adjoint (i : Fin d) (x y : SchwartzSubmodule d) :
    ⟪onSchwartz (Q.raisingCLM i) x, y⟫_ℂ = ⟪x, onSchwartz (Q.loweringCLM i) y⟫_ℂ := by
  rw [← inner_conj_symm, ← onSchwartz_lowering_adjoint, inner_conj_symm]

/-- `[aᵢ, aᵢ†] = 1` on the dense subspace. -/
theorem onSchwartz_lowering_raising (i : Fin d) :
    onSchwartz (Q.loweringCLM i) * onSchwartz (Q.raisingCLM i) -
      onSchwartz (Q.raisingCLM i) * onSchwartz (Q.loweringCLM i) = 1 := by
  rw [onSchwartz_comm, Q.lowering_commutation_raising]
  ext x
  simp [onSchwartz]

/-- The creator of one mode commutes with the annihilator of the other. -/
theorem onSchwartz_raising_lowering {i j : Fin d} (h : i ≠ j) :
    onSchwartz (Q.raisingCLM i) * onSchwartz (Q.loweringCLM j) =
      onSchwartz (Q.loweringCLM j) * onSchwartz (Q.raisingCLM i) := by
  rw [← sub_eq_zero, onSchwartz_comm, Q.raising_commutation_lowering, KroneckerDelta.eq_zero_of_ne h]
  ext x
  simp [onSchwartz]

/-- The creators of two modes commute. -/
theorem onSchwartz_raising_raising (i j : Fin d) :
    onSchwartz (Q.raisingCLM i) * onSchwartz (Q.raisingCLM j) =
      onSchwartz (Q.raisingCLM j) * onSchwartz (Q.raisingCLM i) := by
  rw [← sub_eq_zero, onSchwartz_comm, Q.raising_commutation_raising]
  ext x
  simp [onSchwartz]

/-- The annihilators of two modes commute. -/
theorem onSchwartz_lowering_lowering (i j : Fin d) :
    onSchwartz (Q.loweringCLM i) * onSchwartz (Q.loweringCLM j) =
      onSchwartz (Q.loweringCLM j) * onSchwartz (Q.loweringCLM i) := by
  rw [← sub_eq_zero, onSchwartz_comm, Q.lowering_commutation_lowering]
  ext x
  simp [onSchwartz]

theorem norm_eigenstate (n : Fin d → ℕ) : ‖Q.eigenstate n‖ = 1 := by
  have h : ⟪(Q.eigenstate n : Q.HS), Q.eigenstate n⟫_ℂ = 1 := by
    rw [Q.eigenstates_orthonormal]
    simp
  rw [@norm_eq_sqrt_re_inner ℂ, Submodule.coe_inner, h]
  simp

/-- The mode `s a + t c†` of two commuting bosonic modes is bosonic if `s² - t² = 1`. -/
theorem two_mode_comm {a a' c c' : Module.End ℂ V} (h0 : a * a' - a' * a = 1)
    (h1 : c * c' - c' * c = 1) (hl : a * c = c * a) (hr : c' * a' = a' * c') {s t : ℂ}
    (hst : s * s - t * t = 1) :
    (s • a + t • c') * (s • a' + t • c) - (s • a' + t • c) * (s • a + t • c') = 1 := by
  have e : (s • a + t • c') * (s • a' + t • c) - (s • a' + t • c) * (s • a + t • c') =
      (s * s) • (a * a' - a' * a) - (t * t) • (c * c' - c' * c) +
        (s * t) • (a * c - c * a) + (s * t) • (c' * a' - a' * c') := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  rw [e, h0, h1, hl, hr, sub_self, sub_self, smul_zero, add_zero, add_zero, ← sub_smul, hst,
    one_smul]

variable (Q : HarmonicOscillator 2)

/-- The parametric amplifier `b = √G a₀ + √(G - 1) a₁†` on two oscillator modes. -/
def idealAmplifier (G : ℝ) (hG : 1 ≤ G) : LinearAmplifier (SchwartzSubmodule 2) where
  g := (Real.sqrt G : ℂ)
  a := onSchwartz (Q.loweringCLM 0)
  ad := onSchwartz (Q.raisingCLM 0)
  F := (Real.sqrt (G - 1) : ℂ) • onSchwartz (Q.raisingCLM 1)
  Fd := (Real.sqrt (G - 1) : ℂ) • onSchwartz (Q.loweringCLM 1)
  a_adjoint := onSchwartz_lowering_adjoint Q 0
  F_adjoint x y := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
      onSchwartz_raising_adjoint, Complex.conj_ofReal]
  signal_comm := onSchwartz_lowering_raising Q 0
  F_comm_a := by
    rw [smul_mul_assoc, mul_smul_comm, onSchwartz_raising_lowering Q (by decide)]
  F_comm_ad := by
    rw [smul_mul_assoc, mul_smul_comm, onSchwartz_raising_raising]
  output_comm := by
    have hs : (Real.sqrt G : ℂ) * (Real.sqrt G : ℂ) = (G : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    have ht : (Real.sqrt (G - 1) : ℂ) * (Real.sqrt (G - 1) : ℂ) = (G : ℂ) - 1 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
      push_cast
      ring
    rw [show star (Real.sqrt G : ℂ) = (Real.sqrt G : ℂ) from Complex.conj_ofReal _]
    exact two_mode_comm (onSchwartz_lowering_raising Q 0) (onSchwartz_lowering_raising Q 1)
      (onSchwartz_lowering_lowering Q 0 1) (onSchwartz_raising_raising Q 1 0)
      (by rw [hs, ht, sub_sub_cancel])

theorem idealAmplifier_gain {G : ℝ} (hG : 1 ≤ G) : (idealAmplifier Q G hG).gain = G := by
  simp [LinearAmplifier.gain, idealAmplifier, Complex.normSq_ofReal,
    Real.mul_self_sqrt (show 0 ≤ G by linarith)]

/-- **The limit is attained.** With both modes in the vacuum the ideal amplifier adds exactly
`(1 - 1/G) / 2` quanta, at every gain `G ≥ 1`. -/
theorem idealAmplifier_addedQuanta {G : ℝ} (hG : 1 ≤ G) :
    (idealAmplifier Q G hG).addedQuanta (Q.eigenstate 0) = (1 - 1 / G) / 2 := by
  have hG0 : G ≠ 0 := by linarith
  have hl : onSchwartz (Q.loweringCLM 1) (Q.eigenstate 0) = 0 := by
    simp [onSchwartz, eigenstate_eq, Q.lowering_eigenfunction_zero]
  have hFd : (idealAmplifier Q G hG).Fd (Q.eigenstate 0) = 0 := by
    simp [idealAmplifier, hl]
  have h := variance_sub_variance (idealAmplifier Q G hG).F_adjoint
    (idealAmplifier Q G hG).noise_comm (norm_eigenstate Q 0)
  rw [idealAmplifier_gain, hFd] at h
  rw [LinearAmplifier.addedQuanta, idealAmplifier_gain, LinearAmplifier.noiseQuanta, symVariance,
    hFd]
  simp only [inner_zero_right, zero_smul, sub_zero, norm_zero] at h ⊢
  rw [show ‖_‖ ^ 2 = G - 1 by linarith [h]]
  field_simp
  ring

/-- With both modes in the vacuum, the ideal amplifier adds less than half a quantum at every
finite gain `G ≥ 1`. The high-gain form `1/2 ≤ A` of the limit is therefore false for it. -/
theorem not_half_le_idealAmplifier_addedQuanta {G : ℝ} (hG : 1 ≤ G) :
    ¬ 1 / 2 ≤ (idealAmplifier Q G hG).addedQuanta (Q.eigenstate 0) := by
  rw [idealAmplifier_addedQuanta, not_le]
  have : 0 < 1 / G := one_div_pos.mpr (by linarith)
  linarith

end Ideal

/-! ## The amplifier noise floor at finite gain -/

/-- **Amplifier noise floor at power gain `G`.** The source has the equilibrium density
`quantumJohnsonPSD`, with `E0`, `sigma_Q` and the temperature positive. The amplifier has gain at
least 1 and is in the pure state `ψ`. Its added noise is taken at the same quantum `E0`, converted
to a current density with the same factor `4 σ`, and added to the source density. That sum assumes
no correlation. The state `ψ` is not tied to the thermal source. The total is larger than the
classical density plus `2 E0 σ (1 - 1/G)`, and larger than `2 E0 σ (2 - 1/G)`. The limit on the
added noise is derived from the commutation relations in `LinearAmplifier`. -/
theorem fdt_noise_floor_amplifier_gain (A : LinearAmplifier V) (hG : 1 ≤ A.gain) {ψ : V}
    (hψ : ‖ψ‖ = 1) {E0 sigma_Q : ℝ} {T : Temperature} (hE0 : 0 < E0) (hσ : 0 < sigma_Q)
    (hT : 0 < T.val) :
    johnsonNyquistPSD ((boltzmannConstant LTMCTUnitChoices.SI : ℝ) * T.toReal) sigma_Q +
        2 * E0 * sigma_Q * (1 - 1 / A.gain) <
        quantumJohnsonPSD E0 sigma_Q T + 4 * sigma_Q * (E0 * A.addedQuanta ψ) ∧
      2 * E0 * sigma_Q * (2 - 1 / A.gain) <
        quantumJohnsonPSD E0 sigma_Q T + 4 * sigma_Q * (E0 * A.addedQuanta ψ) := by
  have h := A.added_noise_ge_haus_caves (by linarith) hψ
  have h0 : (1 - 1 / A.gain) / 2 ≤ A.addedQuanta ψ :=
    (div_le_div_of_nonneg_right (le_abs_self _) two_pos.le).trans h
  have h1 := (fdt_quantum_noise_floor hE0 hσ hT).1
  have h2 := zeroPoint_lt_quantumJohnsonPSD hE0 hσ hT
  have h3 := mul_le_mul_of_nonneg_left h0 (mul_pos hE0 hσ).le
  constructor <;> linarith

end

end SKEFTHawking.QuantumNetwork
