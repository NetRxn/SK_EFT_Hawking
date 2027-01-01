import Mathlib
import SKEFTHawking.GalileanPressure

/-!
# Transmission of layered and smooth acoustic profiles

Longitudinal sound with impedance `Z = W ρ / c` is scattered wherever `Z` varies. In
flux-normalised amplitudes `(a, b)` of the right and left movers, every interface and every
free propagation acts by a matrix of `SU(1,1)`, and the transmitted fraction is `1 / |α|²`
with `α` the upper left entry. Writing `|α| = cosh θ`, the rapidities `θ` add at most, which
gives a lower bound on the transmission that does not depend on the frequency.
The argument and the monotone case follow M. Visser, "Some general bounds for 1-D scattering",
quant-ph/9901030. No novelty is claimed.

Scope: one longitudinal channel with a real positive impedance. Dispersion, damping and
transverse channels are not included. The coordinate is a travel time, in which a horizon lies
at infinity. Profiles here are cut at a finite distance from it. The rapidity is bounded
uniformly in the cut by the total variation of `log Z`, and the limit itself is not taken.
The time `t` is the shifted time of the moving fluid. The change of coordinates that leads
from the moving fluid to the wave equation used here is not formalised.
-/

noncomputable section

namespace SKEFTHawking.LayeredTransmission

open Matrix GalileanPressure ComplexConjugate

/-! ## The group `SU(1,1)` and its rapidity -/

/-- Membership in `SU(1,1)`: `T = (α, β; conj β, conj α)` with `|α|² - |β|² = 1`. -/
structure IsSU11 (T : Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  /-- The lower right entry is the conjugate of the upper left one. -/
  diag : T 1 1 = conj (T 0 0)
  /-- The lower left entry is the conjugate of the upper right one. -/
  off : T 1 0 = conj (T 0 1)
  /-- Flux conservation. -/
  flux : ‖T 0 0‖ ^ 2 - ‖T 0 1‖ ^ 2 = 1

/-- The transmitted fraction `1 / |α|²`. Its meaning as a flux ratio is
`transmitted_reflected`. -/
def transmitted (T : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := 1 / ‖T 0 0‖ ^ 2

/-- The rapidity `θ ≥ 0` with `|α| = cosh θ`. -/
def rapidity (T : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := Real.arcosh ‖T 0 0‖

variable {S T : Matrix (Fin 2) (Fin 2) ℂ}

/-- The upper left entry has modulus at least one. -/
theorem IsSU11.one_le (h : IsSU11 T) : 1 ≤ ‖T 0 0‖ := by
  nlinarith [h.flux, norm_nonneg (T 0 0), sq_nonneg ‖T 0 1‖]

/-- `|α| = cosh θ`. -/
theorem IsSU11.cosh_rapidity (h : IsSU11 T) : Real.cosh (rapidity T) = ‖T 0 0‖ :=
  Real.cosh_arcosh h.one_le

/-- `|β| = sinh θ`. -/
theorem IsSU11.sinh_rapidity (h : IsSU11 T) : Real.sinh (rapidity T) = ‖T 0 1‖ := by
  rw [rapidity, Real.sinh_arcosh h.one_le, show ‖T 0 0‖ ^ 2 - 1 = ‖T 0 1‖ ^ 2 by
    linarith [h.flux], Real.sqrt_sq (norm_nonneg _)]

/-- The identity matrix belongs to `SU(1,1)`. -/
theorem IsSU11.one : IsSU11 1 := ⟨by simp, by simp, by simp⟩

private theorem mul_entry (S T : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (S * T) i j = S i 0 * T 0 j + S i 1 * T 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- `SU(1,1)` is closed under products. -/
theorem IsSU11.mul (hS : IsSU11 S) (hT : IsSU11 T) : IsSU11 (S * T) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_entry, mul_entry]
    simp only [hS.diag, hS.off, hT.diag, hT.off, map_add, map_mul, Complex.conj_conj]
    ring
  · rw [mul_entry, mul_entry]
    simp only [hS.diag, hS.off, hT.diag, hT.off, map_add, map_mul, Complex.conj_conj]
    ring
  · have h₁ := hS.flux
    have h₂ := hT.flux
    rw [mul_entry, mul_entry, hT.diag, hT.off]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] at h₁ h₂ ⊢
    linear_combination ((T 0 0).re * (T 0 0).re + (T 0 0).im * (T 0 0).im -
      ((T 0 1).re * (T 0 1).re + (T 0 1).im * (T 0 1).im)) * h₁ + h₂

/-- Rapidities add at most: `θ(S T) ≤ θ(S) + θ(T)`. -/
theorem rapidity_mul_le (hS : IsSU11 S) (hT : IsSU11 T) :
    rapidity (S * T) ≤ rapidity S + rapidity T := by
  have hs : 0 ≤ rapidity S := Real.arcosh_nonneg hS.one_le
  have ht : 0 ≤ rapidity T := Real.arcosh_nonneg hT.one_le
  have hst : 0 ≤ rapidity (S * T) := Real.arcosh_nonneg (hS.mul hT).one_le
  rw [← abs_of_nonneg hst, ← abs_of_nonneg (add_nonneg hs ht), ← Real.cosh_le_cosh,
    (hS.mul hT).cosh_rapidity, Real.cosh_add, hS.cosh_rapidity, hT.cosh_rapidity,
    hS.sinh_rapidity, hT.sinh_rapidity, mul_entry, hT.off]
  refine (norm_add_le _ _).trans ?_
  simp

/-- The transmitted fraction is `sech² θ`. -/
theorem transmitted_eq_sech (h : IsSU11 T) :
    transmitted T = 1 / Real.cosh (rapidity T) ^ 2 := by
  rw [transmitted, h.cosh_rapidity]

/-- No more than the incident flux is transmitted. -/
theorem transmitted_le_one (h : IsSU11 T) : transmitted T ≤ 1 := by
  have h₁ := h.one_le
  unfold transmitted
  rw [div_le_one (by positivity)]
  nlinarith

/-- A bound on the rapidity is a lower bound on the transmission. -/
theorem sech_sq_le_transmitted (h : IsSU11 T) {s : ℝ} (hs : rapidity T ≤ s) :
    1 / Real.cosh s ^ 2 ≤ transmitted T := by
  have h₀ : 0 ≤ rapidity T := Real.arcosh_nonneg h.one_le
  rw [transmitted_eq_sech h]
  have hc : Real.cosh (rapidity T) ≤ Real.cosh s := by
    rw [Real.cosh_le_cosh, abs_of_nonneg h₀, abs_of_nonneg (h₀.trans hs)]
    exact hs
  have := Real.cosh_pos (rapidity T)
  gcongr

/-- Flux balance with no wave coming in from the right. For incoming amplitude `a` from the
left and reflected amplitude `b`, the transmitted flux fraction is `1 / |α|²` and the
reflected fraction is the rest. -/
theorem transmitted_reflected (h : IsSU11 T) {a b a' : ℂ} (ha : a ≠ 0)
    (hs : T *ᵥ ![a, b] = ![a', 0]) :
    ‖a'‖ ^ 2 / ‖a‖ ^ 2 = transmitted T ∧ ‖b‖ ^ 2 / ‖a‖ ^ 2 = 1 - transmitted T := by
  have h₀ := congrFun hs 0
  have h₁ := congrFun hs 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one,
    h.diag, h.off] at h₀ h₁
  have hα : 0 < ‖T 0 0‖ := zero_lt_one.trans_le h.one_le
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb : ‖T 0 0‖ * ‖b‖ = ‖T 0 1‖ * ‖a‖ := by
    have := congrArg norm (eq_neg_of_add_eq_zero_right h₁)
    simpa using this
  have hn : T 0 0 * conj (T 0 0) - T 0 1 * conj (T 0 1) = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_sub, ← Complex.sq_norm,
      ← Complex.sq_norm, h.flux, Complex.ofReal_one]
  have ht : ‖T 0 0‖ * ‖a'‖ = ‖a‖ := by
    have : conj (T 0 0) * a' = a := by
      linear_combination (-conj (T 0 0)) * h₀ + T 0 1 * h₁ + a * hn
    simpa using congrArg norm this
  have hf := h.flux
  unfold transmitted
  constructor
  · rw [← ht]
    have : 0 < ‖a'‖ := by
      by_contra hc
      have : ‖a'‖ = 0 := le_antisymm (not_lt.mp hc) (norm_nonneg _)
      rw [this, mul_zero] at ht
      exact ha'.ne ht
    field_simp
  · have hb' : ‖b‖ = ‖T 0 1‖ * ‖a‖ / ‖T 0 0‖ := by
      rw [eq_div_iff hα.ne']
      linarith
    rw [hb']
    field_simp
    linarith

/-- The wave going out on the right is a superposition of the two incoming waves `a` (left)
and `b'` (right), with weights whose squared moduli are `Γ` and `1 - Γ`. No conjugate
amplitude enters, so occupations combine with these weights. -/
theorem outgoing_amplitude (h : IsSU11 T) :
    ∃ t r : ℂ, ‖t‖ ^ 2 = transmitted T ∧ ‖r‖ ^ 2 = 1 - transmitted T ∧
      ∀ a b a' b' : ℂ, T *ᵥ ![a, b] = ![a', b'] → a' = t * a + r * b' := by
  have hα : 0 < ‖T 0 0‖ := zero_lt_one.trans_le h.one_le
  have hα₀ : conj (T 0 0) ≠ 0 := by simpa using norm_pos_iff.mp hα
  refine ⟨1 / conj (T 0 0), T 0 1 / conj (T 0 0), by simp [transmitted], ?_, ?_⟩
  · have hf := h.flux
    simp only [norm_div, RCLike.norm_conj, transmitted]
    field_simp
    linarith
  · intro a b a' b' hs
    have h₀ := congrFun hs 0
    have h₁ := congrFun hs 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one,
      h.diag, h.off] at h₀ h₁
    have hn : T 0 0 * conj (T 0 0) - T 0 1 * conj (T 0 1) = 1 := by
      rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_sub, ← Complex.sq_norm,
        ← Complex.sq_norm, h.flux, Complex.ofReal_one]
    field_simp
    linear_combination (-conj (T 0 0)) * h₀ + T 0 1 * h₁ + a * hn

/-! ## Interfaces, propagation and finite stacks -/

/-- The contrast `(Z' - Z) / (Z' + Z)` of an interface. The field amplitude reflected back
into the first layer carries the opposite sign, see `interface_reflection`. -/
def contrast (Z Z' : ℝ) : ℝ := (Z' - Z) / (Z' + Z)

/-- Interface matrix for flux-normalised amplitudes, from the layer `Z` to the layer `Z'`. -/
def interface (Z Z' : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / √(1 - contrast Z Z' ^ 2) : ℝ) : ℂ) • !![1, (contrast Z Z' : ℂ); (contrast Z Z' : ℂ), 1]

/-- Free propagation through a layer: the movers pick up opposite phases. -/
def propagation (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (φ * Complex.I), 0; 0, Complex.exp (-(φ * Complex.I))]

/-- Half the logarithmic impedance step. -/
def halfLogStep (Z Z' : ℝ) : ℝ := (Real.log Z' - Real.log Z) / 2

private theorem exp_halfLogStep_sq {Z Z' : ℝ} (hZ : 0 < Z) (hZ' : 0 < Z') :
    Z' = Real.exp (halfLogStep Z Z') ^ 2 * Z := by
  rw [← Real.exp_natCast_mul, halfLogStep, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
    Real.exp_sub, Real.exp_log hZ, Real.exp_log hZ']
  field_simp

/-- An interface is the hyperbolic rotation by half the logarithmic impedance step. -/
theorem interface_eq {Z Z' : ℝ} (hZ : 0 < Z) (hZ' : 0 < Z') :
    interface Z Z' =
      !![(Real.cosh (halfLogStep Z Z') : ℂ), (Real.sinh (halfLogStep Z Z') : ℂ);
         (Real.sinh (halfLogStep Z Z') : ℂ), (Real.cosh (halfLogStep Z Z') : ℂ)] := by
  have hu := Real.exp_pos (halfLogStep Z Z')
  have he := exp_halfLogStep_sq hZ hZ'
  have hc := Real.cosh_eq (halfLogStep Z Z')
  have hs := Real.sinh_eq (halfLogStep Z Z')
  rw [Real.exp_neg] at hc hs
  set u := Real.exp (halfLogStep Z Z')
  have hr : contrast Z Z' = (u ^ 2 - 1) / (u ^ 2 + 1) := by
    rw [contrast, he]
    field_simp
  have hq : √(1 - contrast Z Z' ^ 2) = 2 * u / (u ^ 2 + 1) := by
    rw [hr, show 1 - ((u ^ 2 - 1) / (u ^ 2 + 1)) ^ 2 = (2 * u / (u ^ 2 + 1)) ^ 2 by
      field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have h₁ : 1 / √(1 - contrast Z Z' ^ 2) = Real.cosh (halfLogStep Z Z') := by
    rw [hq, hc]; field_simp
  have h₂ : 1 / √(1 - contrast Z Z' ^ 2) * contrast Z Z' =
      Real.sinh (halfLogStep Z Z') := by
    rw [hq, hr, hs]; field_simp
  unfold interface
  rw [← h₂, ← h₁]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The interface matrix is exactly the pair of matching conditions: continuity of the
field `(a + b) / √Z` and of the longitudinal current `√Z (a - b)`. -/
theorem interface_matching {Z Z' : ℝ} (hZ : 0 < Z) (hZ' : 0 < Z') (a b a' b' : ℂ) :
    interface Z Z' *ᵥ ![a, b] = ![a', b'] ↔
      (a + b) / (√Z : ℂ) = (a' + b') / (√Z' : ℂ) ∧
        (√Z : ℂ) * (a - b) = (√Z' : ℂ) * (a' - b') := by
  have hu := Real.exp_pos (halfLogStep Z Z')
  have hq : √Z' = Real.exp (halfLogStep Z Z') * √Z := by
    conv_lhs => rw [exp_halfLogStep_sq hZ hZ']
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu.le]
  have hc := Real.cosh_eq (halfLogStep Z Z')
  have hs := Real.sinh_eq (halfLogStep Z Z')
  rw [Real.exp_neg] at hc hs
  rw [interface_eq hZ hZ', hq, hc, hs]
  set u := Real.exp (halfLogStep Z Z')
  have hz : (√Z : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hZ).ne'
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have key : (a + b) / (√Z : ℂ) = (a' + b') / ((u * √Z : ℝ) : ℂ) ∧
      (√Z : ℂ) * (a - b) = ((u * √Z : ℝ) : ℂ) * (a' - b') ↔
      u * (a + b) = a' + b' ∧ a - b = u * (a' - b') := by
    push_cast
    refine and_congr ?_ ?_
    · rw [div_eq_div_iff hz (mul_ne_zero hu' hz)]
      constructor
      · intro h
        apply mul_right_cancel₀ hz
        linear_combination h
      · intro h
        linear_combination (√Z : ℂ) * h
    · constructor
      · intro h
        apply mul_left_cancel₀ hz
        linear_combination h
      · intro h
        linear_combination (√Z : ℂ) * h
  rw [key]
  constructor
  · intro h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, of_apply,
      cons_val', cons_val_fin_one] at h₀ h₁
    rw [← h₀, ← h₁]
    push_cast
    constructor <;> field_simp <;> ring
  · rintro ⟨h₀, h₁⟩
    have h₂ : a' - b' = (a - b) / u := by rw [h₁]; field_simp
    ext i
    fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination h₀ / 2 - h₂ / 2
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination h₀ / 2 + h₂ / 2

/-- With no wave from the right, the reflected amplitude of one interface is the amplitude
`R = (Z - Z') / (Z + Z')` of `GalileanPressure.matching_iff`. -/
theorem interface_reflection {Z Z' : ℝ} (hZ : 0 < Z) (hZ' : 0 < Z') {b a' : ℂ}
    (h : interface Z Z' *ᵥ ![1, b] = ![a', 0]) : b = ((Z - Z') / (Z + Z') : ℝ) := by
  obtain ⟨h₁, h₂⟩ := (interface_matching hZ hZ' _ _ _ _).mp h
  have hz : (√Z : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hZ).ne'
  have hz' : (√Z' : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hZ').ne'
  have e : (√Z : ℂ) ^ 2 = Z := by exact_mod_cast Real.sq_sqrt hZ.le
  have e' : (√Z' : ℂ) ^ 2 = Z' := by exact_mod_cast Real.sq_sqrt hZ'.le
  have hs : (Z : ℂ) + Z' ≠ 0 := by exact_mod_cast (add_pos hZ hZ').ne'
  rw [add_zero, div_eq_div_iff hz hz'] at h₁
  push_cast
  rw [eq_div_iff hs, ← e, ← e']
  linear_combination (√Z' : ℂ) * h₁ - (√Z : ℂ) * h₂

/-- Interface matrices conserve the flux. -/
theorem interface_isSU11 {Z Z' : ℝ} (hZ : 0 < Z) (hZ' : 0 < Z') :
    IsSU11 (interface Z Z') := by
  rw [interface_eq hZ hZ']
  refine ⟨by simp [-Complex.ofReal_cosh], by simp [-Complex.ofReal_sinh], ?_⟩
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact Real.cosh_sq_sub_sinh_sq _

/-- The rapidity of an interface is half the modulus of the logarithmic impedance step. -/
theorem rapidity_interface {Z Z' : ℝ} (hZ : 0 < Z) (hZ' : 0 < Z') :
    rapidity (interface Z Z') = |halfLogStep Z Z'| := by
  rw [rapidity, interface_eq hZ hZ']
  simp only [of_apply, cons_val', cons_val_zero, cons_val_fin_one, Complex.norm_real,
    Real.norm_eq_abs]
  rw [abs_of_pos (Real.cosh_pos _), ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg _)]

/-- Propagation matrices conserve the flux. -/
theorem propagation_isSU11 (φ : ℝ) : IsSU11 (propagation φ) := by
  refine ⟨?_, by simp [propagation], ?_⟩
  · simp [propagation, ← Complex.exp_conj]
  · simp [propagation, Complex.norm_exp_ofReal_mul_I]

/-- Propagation does not reflect. -/
theorem rapidity_propagation (φ : ℝ) : rapidity (propagation φ) = 0 := by
  simp [rapidity, propagation, Complex.norm_exp_ofReal_mul_I]

/-- Transfer matrix through the interfaces between `Z 0, ..., Z n`, with the phase `φ i`
collected in the layer `i < n`. Only `Z 0, ..., Z n` and `φ 0, ..., φ (n - 1)` enter. -/
def stack (Z φ : ℕ → ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | n + 1 => interface (Z n) (Z (n + 1)) * propagation (φ n) * stack Z φ n

variable {Z : ℕ → ℝ} {n : ℕ}

/-- The transfer matrix of a stack conserves the flux. -/
theorem stack_isSU11 (φ : ℕ → ℝ) (hZ : ∀ i ≤ n, 0 < Z i) : IsSU11 (stack Z φ n) := by
  induction n with
  | zero => exact IsSU11.one
  | succ n ih =>
    exact ((interface_isSU11 (hZ n n.le_succ) (hZ _ le_rfl)).mul (propagation_isSU11 _)).mul
      (ih fun i hi ↦ hZ i (hi.trans n.le_succ))

/-- The rapidity of a stack is at most half the total variation of `log Z`. -/
theorem rapidity_stack_le (φ : ℕ → ℝ) (hZ : ∀ i ≤ n, 0 < Z i) :
    rapidity (stack Z φ n) ≤
      (∑ i ∈ Finset.range n, |Real.log (Z (i + 1)) - Real.log (Z i)|) / 2 := by
  induction n with
  | zero => simp [stack, rapidity]
  | succ n ih =>
    have hZ' : ∀ i ≤ n, 0 < Z i := fun i hi ↦ hZ i (hi.trans n.le_succ)
    have hI := interface_isSU11 (hZ n n.le_succ) (hZ _ le_rfl)
    have h₁ := rapidity_mul_le (hI.mul (propagation_isSU11 (φ n))) (stack_isSU11 φ hZ')
    have h₂ := rapidity_mul_le hI (propagation_isSU11 (φ n))
    rw [rapidity_propagation, rapidity_interface (hZ n n.le_succ) (hZ _ le_rfl), halfLogStep,
      abs_div, abs_two, add_zero] at h₂
    have h₃ := ih hZ'
    rw [Finset.sum_range_succ, add_div]
    change rapidity (interface (Z n) (Z (n + 1)) * propagation (φ n) * stack Z φ n) ≤ _
    linarith

/-- Lower bound on the transmission of any stack, for every choice of the phases:
`Γ ≥ sech² (½ ∑ |log Z (i+1) - log Z i|)`. -/
theorem sech_sq_le_transmitted_stack (φ : ℕ → ℝ) (hZ : ∀ i ≤ n, 0 < Z i) :
    1 / Real.cosh
        ((∑ i ∈ Finset.range n, |Real.log (Z (i + 1)) - Real.log (Z i)|) / 2) ^ 2 ≤
      transmitted (stack Z φ n) :=
  sech_sq_le_transmitted (stack_isSU11 φ hZ) (rapidity_stack_le φ hZ)

/-- The step formula of `GalileanPressure` is `sech²` of half the logarithmic step. -/
theorem sech_sq_halfLogStep {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / Real.cosh (halfLogStep a b) ^ 2 = transmission a b := by
  have hu := Real.exp_pos (halfLogStep a b)
  have he := exp_halfLogStep_sq ha hb
  have hc := Real.cosh_eq (halfLogStep a b)
  rw [Real.exp_neg] at hc
  rw [hc, transmission]
  set u := Real.exp (halfLogStep a b)
  rw [he]
  field_simp
  ring

/-- At zero frequency only the end impedances matter, whatever lies in between. -/
theorem stack_zero (hZ : ∀ i ≤ n, 0 < Z i) :
    stack Z 0 n = interface (Z 0) (Z n) := by
  have hp : propagation 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [propagation]
  induction n with
  | zero =>
    rw [interface_eq (hZ 0 le_rfl) (hZ 0 le_rfl)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [stack, halfLogStep]
  | succ n ih =>
    rw [stack, ih fun i hi ↦ hZ i (hi.trans n.le_succ), Pi.zero_apply, hp, mul_one,
      interface_eq (hZ n n.le_succ) (hZ _ le_rfl), interface_eq (hZ 0 n.succ.zero_le)
        (hZ n n.le_succ), interface_eq (hZ 0 n.succ.zero_le) (hZ _ le_rfl),
      show halfLogStep (Z 0) (Z (n + 1)) =
        halfLogStep (Z n) (Z (n + 1)) + halfLogStep (Z 0) (Z n) by unfold halfLogStep; ring,
      Real.cosh_add, Real.sinh_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The zero-frequency transmission of every stack is the single-step value
`4 Z₀ Zₙ / (Z₀ + Zₙ)²` of its end impedances. -/
theorem transmitted_stack_zero (hZ : ∀ i ≤ n, 0 < Z i) :
    transmitted (stack Z 0 n) = transmission (Z 0) (Z n) := by
  have h₀ := hZ 0 n.zero_le
  have h₁ := hZ n le_rfl
  rw [stack_zero hZ, transmitted_eq_sech (interface_isSU11 h₀ h₁), rapidity_interface h₀ h₁,
    Real.cosh_abs, sech_sq_halfLogStep h₀ h₁]

private theorem sum_abs_of_monotoneOn {f : ℕ → ℝ}
    (hf : MonotoneOn f (Set.Iic n) ∨ AntitoneOn f (Set.Iic n)) :
    ∑ i ∈ Finset.range n, |f (i + 1) - f i| = |f n - f 0| := by
  rcases hf with hf | hf
  · rw [abs_of_nonneg (sub_nonneg.mpr (hf (Set.mem_Iic.mpr n.zero_le) Set.self_mem_Iic
      n.zero_le)), ← Finset.sum_range_sub]
    refine Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (sub_nonneg.mpr ?_)
    have := Finset.mem_range.mp hi
    exact hf (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) i.le_succ
  · rw [abs_of_nonpos (sub_nonpos.mpr (hf (Set.mem_Iic.mpr n.zero_le) Set.self_mem_Iic
      n.zero_le)), ← Finset.sum_range_sub, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ abs_of_nonpos (sub_nonpos.mpr ?_)
    have := Finset.mem_range.mp hi
    exact hf (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) i.le_succ

/-- For a monotone impedance profile, the transmission at any phases is at least the
single-step value of the end impedances. -/
theorem transmission_le_transmitted_stack (φ : ℕ → ℝ) (hZ : ∀ i ≤ n, 0 < Z i)
    (hm : MonotoneOn Z (Set.Iic n) ∨ AntitoneOn Z (Set.Iic n)) :
    transmission (Z 0) (Z n) ≤ transmitted (stack Z φ n) := by
  have hl : MonotoneOn (fun i ↦ Real.log (Z i)) (Set.Iic n) ∨
      AntitoneOn (fun i ↦ Real.log (Z i)) (Set.Iic n) :=
    hm.imp (fun h i hi j hj hij ↦ Real.log_le_log (hZ i hi) (h hi hj hij))
      (fun h i hi j hj hij ↦ Real.log_le_log (hZ j hj) (h hi hj hij))
  have h := sech_sq_le_transmitted_stack φ hZ
  rw [sum_abs_of_monotoneOn hl] at h
  rw [← sech_sq_halfLogStep (hZ 0 n.zero_le) (hZ n le_rfl),
    ← Real.cosh_abs (halfLogStep _ _), halfLogStep, abs_div, abs_two]
  exact h

/-- For a monotone impedance profile with travel times `τ i`, the transmission at zero
frequency is the smallest one over all real frequencies `ω`. -/
theorem isLeast_transmitted_zero (τ : ℕ → ℝ) (hZ : ∀ i ≤ n, 0 < Z i)
    (hm : MonotoneOn Z (Set.Iic n) ∨ AntitoneOn Z (Set.Iic n)) :
    IsLeast (Set.range fun ω : ℝ ↦ transmitted (stack Z (ω • τ) n))
      (transmission (Z 0) (Z n)) := by
  refine ⟨⟨0, ?_⟩, ?_⟩
  · simpa using transmitted_stack_zero hZ
  · rintro _ ⟨ω, rfl⟩
    exact transmission_le_transmitted_stack _ hZ hm

/-! ### Two explicit three-layer stacks -/

private theorem norm_three_layer {z₀ z₁ z₂ : ℝ} (h₀ : 0 < z₀) (h₁ : 0 < z₁) (h₂ : 0 < z₂) :
    ‖(stack (fun i ↦ if i = 0 then z₀ else if i = 1 then z₁ else z₂)
        (fun i ↦ if i = 1 then Real.pi / 2 else 0) 2) 0 0‖ =
      |Real.cosh (halfLogStep z₁ z₂ - halfLogStep z₀ z₁)| := by
  have hI : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hI' : Complex.exp (-(((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg, hI, Complex.inv_I]
  have e : (stack (fun i ↦ if i = 0 then z₀ else if i = 1 then z₁ else z₂)
        (fun i ↦ if i = 1 then Real.pi / 2 else 0) 2) 0 0 =
      (Real.cosh (halfLogStep z₁ z₂ - halfLogStep z₀ z₁) : ℂ) * Complex.I := by
    simp only [stack, interface_eq h₀ h₁, interface_eq h₁ h₂, propagation, mul_one, zero_ne_one,
      ite_true, ite_false, one_ne_zero, zero_add, Nat.reduceAdd, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, hI, hI', Real.cosh_sub]
    simp
    ring
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Monotonicity cannot be dropped. For the bump `1, 4, 1` the transmission is `1` at zero
frequency and `64 / 289` when the middle layer is a quarter wave thick. The second value
equals the general lower bound, so that bound is attained. -/
theorem bump_control :
    let Z : ℕ → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then 4 else 1
    let φ : ℕ → ℝ := fun i ↦ if i = 1 then Real.pi / 2 else 0
    transmitted (stack Z 0 2) = 1 ∧ transmitted (stack Z φ 2) = 64 / 289 ∧
      1 / Real.cosh ((∑ i ∈ Finset.range 2,
        |Real.log (Z (i + 1)) - Real.log (Z i)|) / 2) ^ 2 = 64 / 289 := by
  intro Z φ
  have hZ : ∀ i ≤ 2, 0 < Z i := by
    intro i _
    simp only [Z]
    split_ifs <;> norm_num
  have hl : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hc : Real.cosh (Real.log 4) = 17 / 8 := by
    rw [Real.cosh_log (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [transmitted_stack_zero hZ]
    norm_num [Z, transmission]
  · rw [transmitted, norm_three_layer one_pos (by norm_num) one_pos, sq_abs,
      show halfLogStep 4 1 - halfLogStep 1 4 = -Real.log 4 by
        simp [halfLogStep]; ring, Real.cosh_neg, hc]
    norm_num
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Z]
    norm_num [abs_of_pos hl, hc]

/-- The minimum at zero frequency can be strict. The graded stack `1, 2, 4` transmits
`16 / 25` at zero frequency and everything when its middle layer is a quarter wave thick. -/
theorem graded_control :
    let Z : ℕ → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 4
    let φ : ℕ → ℝ := fun i ↦ if i = 1 then Real.pi / 2 else 0
    transmitted (stack Z 0 2) = 16 / 25 ∧ transmitted (stack Z φ 2) = 1 := by
  intro Z φ
  have hZ : ∀ i ≤ 2, 0 < Z i := by
    intro i _
    simp only [Z]
    split_ifs <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [transmitted_stack_zero hZ]
    norm_num [Z, transmission]
  · have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [transmitted, norm_three_layer one_pos two_pos (by norm_num),
      show halfLogStep 2 4 - halfLogStep 1 2 = 0 by simp [halfLogStep, h4]; ring]
    simp

/-! ## Occupation numbers and the condensate -/

/-- Occupation of the outgoing mode: `Γ` of the occupation `n` emitted at the horizon plus
`1 - Γ` of the occupation `m` arriving from the lead. The weights are those of
`outgoing_amplitude`, for uncorrelated incoming modes. This is a definition; no quantum
expectation value is computed. -/
def occupationOut (Γ n m : ℝ) : ℝ := Γ * n + (1 - Γ) * m

/-- With vacuum arriving from the lead, a monotone profile lets through at every frequency
at least the fraction `Γ₀` fixed by the end impedances and at most the whole of `N`. -/
theorem occupationOut_bounds (φ : ℕ → ℝ) (hZ : ∀ i ≤ n, 0 < Z i)
    (hm : MonotoneOn Z (Set.Iic n) ∨ AntitoneOn Z (Set.Iic n)) {N : ℝ} (hN : 0 ≤ N) :
    transmission (Z 0) (Z n) * N ≤ occupationOut (transmitted (stack Z φ n)) N 0 ∧
      occupationOut (transmitted (stack Z φ n)) N 0 ≤ N := by
  rw [occupationOut, mul_zero, add_zero]
  exact ⟨mul_le_mul_of_nonneg_right (transmission_le_transmitted_stack φ hZ hm) hN,
    mul_le_of_le_one_left hN (transmitted_le_one (stack_isSU11 φ hZ))⟩

/-- Condensate of fixed width with `c² = g ρ`. Conservation of the current between the sonic
point, where the flow speed is `cH`, and the lead, where it is `M cR`, fixes the impedance
ratio `Z_H / Z_R = M^(1/3)`. -/
theorem condensate_impedance_ratio {W g ρH ρR cH cR M : ℝ} (hW : 0 < W) (hg : 0 < g)
    (hH : 0 < cH) (hR : 0 < cR) (eH : cH ^ 2 = g * ρH) (eR : cR ^ 2 = g * ρR)
    (hJ : ρH * cH = ρR * (M * cR)) :
    impedance W ρH cH = M ^ (1 / 3 : ℝ) * impedance W ρR cR := by
  have h₁ : ρH = cH ^ 2 / g := by rw [eH]; field_simp
  have h₂ : ρR = cR ^ 2 / g := by rw [eR]; field_simp
  subst h₁ h₂
  have hc : cH ^ 3 = M * cR ^ 3 := by
    field_simp at hJ
    linarith
  have hq : M ^ (1 / 3 : ℝ) = cH / cR := by
    have : M = (cH / cR) ^ 3 := by rw [div_pow, hc]; field_simp
    rw [this, one_div, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
  rw [hq]
  unfold impedance
  field_simp

/-- A cube root bound turned into a transmission bound. -/
private theorem transmission_ge_of_cube {K q M ε : ℝ} (hK : 0 < K) (hq : 0 < q)
    (hM : M ≤ 1) (hqM : q ^ 3 ≤ M) (hε : 1 - ((1 - q) / (1 + q)) ^ 2 ≥ ε) :
    ε ≤ transmission (M ^ (1 / 3 : ℝ) * K) K := by
  have hM₀ : 0 ≤ M := (pow_pos hq 3).le.trans hqM
  set m := M ^ (1 / 3 : ℝ)
  have hm : q ≤ m := by
    have := Real.rpow_le_rpow (pow_pos hq 3).le hqM (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [one_div, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.pow_rpow_inv_natCast hq.le (by norm_num), ← one_div] at this
  have hm₁ : m ≤ 1 := Real.rpow_le_one hM₀ hM (by norm_num)
  have hmp : 0 < m := hq.trans_le hm
  have e : transmission (m * K) K = 1 - ((1 - m) / (1 + m)) ^ 2 := by
    unfold transmission
    field_simp
    ring
  have hle : (1 - m) / (1 + m) ≤ (1 - q) / (1 + q) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h₀ : 0 ≤ (1 - m) / (1 + m) := div_nonneg (by linarith) (by linarith)
  rw [e]
  nlinarith

/-- Zero-frequency numbers for the condensate with the impedance ratio `M^(1/3)` of
`condensate_impedance_ratio` and lead Mach number `M ≤ 1`: the transmission is at least
`0.9977` for `M ≥ 3/4` and at least `0.866` for `M ≥ 1/10`. -/
theorem condensate_step_ge {M K : ℝ} (hK : 0 < K) (hM₁ : M ≤ 1) :
    (3 / 4 ≤ M → 0.9977 ≤ transmission (M ^ (1 / 3 : ℝ) * K) K) ∧
      (1 / 10 ≤ M → 0.866 ≤ transmission (M ^ (1 / 3 : ℝ) * K) K) :=
  ⟨fun hM ↦ transmission_ge_of_cube (q := 0.9085) hK (by norm_num) hM₁
      (le_trans (by norm_num) hM) (by norm_num),
    fun hM ↦ transmission_ge_of_cube (q := 0.46415) hK (by norm_num) hM₁
      (le_trans (by norm_num) hM) (by norm_num)⟩

/-- The numbers of `condensate_step_ge` hold at every frequency when the impedance is monotone
between horizon and lead. -/
theorem condensate_transmission_ge (φ : ℕ → ℝ) {M : ℝ} (hM₁ : M ≤ 1)
    (hZ : ∀ i ≤ n, 0 < Z i) (hm : MonotoneOn Z (Set.Iic n))
    (hr : Z 0 = M ^ (1 / 3 : ℝ) * Z n) :
    (3 / 4 ≤ M → 0.9977 ≤ transmitted (stack Z φ n)) ∧
      (1 / 10 ≤ M → 0.866 ≤ transmitted (stack Z φ n)) := by
  have h := transmission_le_transmitted_stack φ hZ (.inl hm)
  rw [hr] at h
  exact (condensate_step_ge (hZ n le_rfl) hM₁).imp (fun g hM ↦ (g hM).trans h)
    fun g hM ↦ (g hM).trans h

/-- The numbers of `condensate_transmission_ge` from the data of the condensate: fixed width,
`c² = g ρ`, conserved current, and impedance monotone between the sonic point and the lead. -/
theorem condensate_transmission_of_current (φ : ℕ → ℝ) {W g ρH ρR cH cR M : ℝ} (hW : 0 < W)
    (hg : 0 < g) (hH : 0 < cH) (hR : 0 < cR) (eH : cH ^ 2 = g * ρH) (eR : cR ^ 2 = g * ρR)
    (hJ : ρH * cH = ρR * (M * cR)) (hM₁ : M ≤ 1) (hZ : ∀ i ≤ n, 0 < Z i)
    (hm : MonotoneOn Z (Set.Iic n)) (h₀ : Z 0 = impedance W ρH cH)
    (hn : Z n = impedance W ρR cR) :
    (3 / 4 ≤ M → 0.9977 ≤ transmitted (stack Z φ n)) ∧
      (1 / 10 ≤ M → 0.866 ≤ transmitted (stack Z φ n)) :=
  condensate_transmission_ge φ hM₁ hZ hm
    (by rw [h₀, hn]; exact condensate_impedance_ratio hW hg hH hR eH eR hJ)

/-! ## Smooth impedance profiles

The wave equation is `-Z ∂_t² π + ∂_ξ (Z ∂_ξ π) = 0` with the travel time `ξ` as coordinate.
Here `t` is the shifted time, and the change of coordinates from the moving fluid is not
formalised.
-/

section Smooth

open Set

/-- For `π = exp (-i ω t) f(ξ)` the wave equation is `(Z f')' = -ω² Z f`. -/
theorem wave_equation_iff (Z : ℝ → ℝ) (f : ℝ → ℂ) (ω t ξ : ℝ) :
    let π : ℝ → ℝ → ℂ := fun t x ↦ Complex.exp (-(Complex.I * ω) * t) * f x
    (-(Z ξ : ℂ) * deriv (fun s ↦ deriv (fun s' ↦ π s' ξ) s) t +
        deriv (fun x ↦ (Z x : ℂ) * deriv (π t) x) ξ = 0) ↔
      deriv (fun x ↦ (Z x : ℂ) * deriv f x) ξ = -(ω : ℂ) ^ 2 * Z ξ * f ξ := by
  intro π
  have h₁ (c : ℂ) (s : ℝ) :
      HasDerivAt (fun s' : ℝ ↦ Complex.exp (-(Complex.I * ω) * s') * c)
        (Complex.exp (-(Complex.I * ω) * s) * (-(Complex.I * ω) * c)) s := by
    have h := (((hasDerivAt_id' s).ofReal_comp.const_mul (-(Complex.I * (ω : ℂ)))).cexp).mul_const c
    convert h using 1
    push_cast
    ring
  have h₂ : (fun s ↦ deriv (fun s' ↦ π s' ξ) s) =
      fun s : ℝ ↦ Complex.exp (-(Complex.I * ω) * s) * (-(Complex.I * ω) * f ξ) :=
    funext fun s ↦ (h₁ (f ξ) s).deriv
  have h₃ : (fun x ↦ (Z x : ℂ) * deriv (π t) x) =
      fun x ↦ Complex.exp (-(Complex.I * ω) * t) * ((Z x : ℂ) * deriv f x) := by
    funext x
    change _ * deriv (fun y ↦ Complex.exp (-(Complex.I * ω) * t) * f y) x = _
    rw [deriv_const_mul_field]
    ring
  rw [h₂, (h₁ _ t).deriv, h₃, deriv_const_mul_field]
  have he := Complex.exp_ne_zero (-(Complex.I * ω) * t)
  constructor
  · intro h
    apply mul_left_cancel₀ he
    linear_combination h + Complex.exp (-(Complex.I * ω) * t) * ω ^ 2 * Z ξ * f ξ * Complex.I_sq
  · intro h
    linear_combination Complex.exp (-(Complex.I * ω) * t) * h -
      Complex.exp (-(Complex.I * ω) * t) * ω ^ 2 * Z ξ * f ξ * Complex.I_sq

/-- The flux-normalised movers on `[a, b]` at frequency `ω`, for a profile `Z` with derivative
`Z'`: `A' = i ω A + ½ (log Z)' B` and `B' = -i ω B + ½ (log Z)' A`. -/
def IsMovers (Z Z' : ℝ → ℝ) (ω a b : ℝ) (A B : ℝ → ℂ) : Prop :=
  ∀ x ∈ Icc a b,
    HasDerivWithinAt A (Complex.I * ω * A x + ((Z' x / Z x / 2 : ℝ) : ℂ) * B x) (Icc a b) x ∧
    HasDerivWithinAt B (-(Complex.I * ω) * B x + ((Z' x / Z x / 2 : ℝ) : ℂ) * A x) (Icc a b) x

variable {Z Z' : ℝ → ℝ} {ω a b : ℝ} {A B : ℝ → ℂ}

/-- The movers of a solution `f` of the wave equation with current `J = Z f'`:
`A, B = (√Z f ± J / (i ω √Z)) / 2` satisfy the equations of `IsMovers`. -/
theorem isMovers_of_wave (hω : ω ≠ 0) (hZ : ∀ x ∈ Icc a b, 0 < Z x)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt Z (Z' x) (Icc a b) x) {f J : ℝ → ℂ}
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (J x / Z x) (Icc a b) x)
    (hJ : ∀ x ∈ Icc a b, HasDerivWithinAt J (-(ω : ℂ) ^ 2 * Z x * f x) (Icc a b) x) :
    IsMovers Z Z' ω a b
      (fun x ↦ ((√(Z x) : ℂ) * f x + J x / (Complex.I * ω * (√(Z x) : ℂ))) / 2)
      (fun x ↦ ((√(Z x) : ℂ) * f x - J x / (Complex.I * ω * (√(Z x) : ℂ))) / 2) := by
  intro x hx
  have hz := hZ x hx
  have hq₀ : (√(Z x) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hz).ne'
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
  have hI := Complex.I_ne_zero
  have e : (Z x : ℂ) = (√(Z x) : ℂ) ^ 2 := by exact_mod_cast (Real.sq_sqrt hz.le).symm
  have hq : HasDerivWithinAt (fun y ↦ (√(Z y) : ℂ)) ((Z' x / (2 * √(Z x)) : ℝ) : ℂ)
      (Icc a b) x := ((hd x hx).sqrt hz.ne').ofReal_comp
  have h₁ := hq.mul (hf x hx)
  have h₂ := (hJ x hx).div (hq.const_mul (Complex.I * (ω : ℂ)))
    (mul_ne_zero (mul_ne_zero hI hω') hq₀)
  constructor
  · convert (h₁.add h₂).div_const 2 using 1
    push_cast
    rw [e]
    field_simp
    linear_combination ((√(Z x) : ℂ) ^ 4 * ω ^ 2 * f x * 2) * Complex.I_sq
  · convert (h₁.sub h₂).div_const 2 using 1
    push_cast
    rw [e]
    field_simp
    linear_combination (-(√(Z x) : ℂ) ^ 4 * ω ^ 2 * f x * 2) * Complex.I_sq

/-- Converse of `isMovers_of_wave`: movers `A, B` give the solution `f = (A + B) / √Z` of the
wave equation, with current `J = Z f' = i ω √Z (A - B)`. -/
theorem wave_of_isMovers (hZ : ∀ x ∈ Icc a b, 0 < Z x)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt Z (Z' x) (Icc a b) x) (h : IsMovers Z Z' ω a b A B)
    {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun y ↦ (A y + B y) / (√(Z y) : ℂ))
        (Complex.I * ω * ((√(Z x) : ℂ) * (A x - B x)) / Z x) (Icc a b) x ∧
      HasDerivWithinAt (fun y ↦ Complex.I * ω * ((√(Z y) : ℂ) * (A y - B y)))
        (-(ω : ℂ) ^ 2 * Z x * ((A x + B x) / (√(Z x) : ℂ))) (Icc a b) x := by
  have hz := hZ x hx
  have hq₀ : (√(Z x) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hz).ne'
  have e : (Z x : ℂ) = (√(Z x) : ℂ) ^ 2 := by exact_mod_cast (Real.sq_sqrt hz.le).symm
  have hq : HasDerivWithinAt (fun y ↦ (√(Z y) : ℂ)) ((Z' x / (2 * √(Z x)) : ℝ) : ℂ)
      (Icc a b) x := ((hd x hx).sqrt hz.ne').ofReal_comp
  constructor
  · convert ((h x hx).1.add (h x hx).2).div hq hq₀ using 1
    push_cast
    rw [e]
    field_simp
    simp only [Pi.add_apply]
    ring
  · convert (hq.mul ((h x hx).1.sub (h x hx).2)).const_mul (Complex.I * (ω : ℂ)) using 1
    push_cast
    rw [e]
    field_simp
    simp only [Pi.sub_apply]
    linear_combination (-(2 * (√(Z x) : ℂ) ^ 2 * ω ^ 2 * (A x + B x))) * Complex.I_sq

/-- The flux of the wave is the flux of the movers: `Im (conj f · J) = ω (|A|² - |B|²)` for
`f = (A + B) / √Z` and `J = i ω √Z (A - B)`. -/
theorem wave_flux {z : ℝ} (hz : 0 < z) (ω : ℝ) (A B : ℂ) :
    (conj ((A + B) / (√z : ℂ)) * (Complex.I * ω * ((√z : ℂ) * (A - B)))).im =
      ω * (‖A‖ ^ 2 - ‖B‖ ^ 2) := by
  have hq₀ : (√z : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hz).ne'
  have e : conj ((A + B) / (√z : ℂ)) * (Complex.I * ω * ((√z : ℂ) * (A - B))) =
      Complex.I * ω * (conj (A + B) * (A - B)) := by
    rw [map_div₀, Complex.conj_ofReal]
    field_simp
  rw [e, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [map_add, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem eq_end_of_deriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (h : ∀ x ∈ Icc a b, HasDerivWithinAt g 0 (Icc a b) x) :
    ∀ x ∈ Icc a b, g x = g a :=
  constant_of_has_deriv_right_zero (fun x hx ↦ (h x hx).continuousWithinAt) fun x hx ↦
    (h x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)

private theorem movers_norm_sq (h : IsMovers Z Z' ω a b A B) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun y ↦ ‖A y‖ ^ 2) (Z' x / Z x * (conj (A x) * B x).re) (Icc a b) x ∧
    HasDerivWithinAt (fun y ↦ ‖B y‖ ^ 2) (Z' x / Z x * (conj (A x) * B x).re) (Icc a b) x := by
  obtain ⟨h₁, h₂⟩ := h x hx
  constructor
  · convert h₁.norm_sq using 1
    simp [Complex.inner]
    ring
  · convert h₂.norm_sq using 1
    simp [Complex.inner]
    ring

/-- Conservation of the flux `|A|² - |B|²`. -/
theorem movers_flux (h : IsMovers Z Z' ω a b A B) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖A x‖ ^ 2 - ‖B x‖ ^ 2 = ‖A a‖ ^ 2 - ‖B a‖ ^ 2 := by
  refine eq_end_of_deriv_zero (g := fun y ↦ ‖A y‖ ^ 2 - ‖B y‖ ^ 2) (fun y hy ↦ ?_) x hx
  have h' := movers_norm_sq h hy
  convert h'.1.sub h'.2 using 1
  exact (sub_self _).symm

/-- Backward growth estimate for `P ≥ q` with `|P'| ≤ m √(P² - q²)` and `P b = q`. -/
private theorem growth {P P' m : ℝ → ℝ} {q : ℝ} (hab : a ≤ b)
    (hP : ∀ x ∈ Icc a b, HasDerivWithinAt P (P' x) (Icc a b) x)
    (hm : ContinuousOn m (Icc a b)) (hm₀ : ∀ x ∈ Icc a b, 0 ≤ m x) (hq₀ : 0 ≤ q)
    (hq : ∀ x ∈ Icc a b, q ≤ P x)
    (hb : ∀ x ∈ Icc a b, |P' x| ≤ m x * √(P x ^ 2 - q ^ 2)) (hend : P b = q) :
    P a + √(P a ^ 2 - q ^ 2) ≤ Real.exp (∫ x in a..b, m x) * q := by
  set m' : ℝ → ℝ := IccExtend hab ((Icc a b).domRestrict m) with hm'
  have hc : Continuous m' := (continuousOn_iff_continuous_domRestrict.mp hm).Icc_extend'
  have hmm : ∀ x ∈ Icc a b, m' x = m x := fun x hx ↦ by
    rw [hm', IccExtend_of_mem hab _ hx, domRestrict_apply]
  have hint : ∫ x in a..b, m' x = ∫ x in a..b, m x :=
    intervalIntegral.integral_congr fun x hx ↦ hmm x (by rwa [uIcc_of_le hab] at hx)
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb' : b ∈ Icc a b := right_mem_Icc.mpr hab
  have key : ∀ δ > 0, P a + √(P a ^ 2 - q ^ 2) ≤ Real.exp (∫ x in a..b, m x) * (q + δ) := by
    intro δ hδ
    have hpos : ∀ x ∈ Icc a b, 0 ≤ P x ^ 2 - q ^ 2 := fun x hx ↦ by
      nlinarith [hq x hx]
    have hR : ∀ x ∈ Icc a b, 0 < P x ^ 2 - q ^ 2 + δ ^ 2 := fun x hx ↦ by
      have := hpos x hx
      positivity
    have hS : ∀ x ∈ Icc a b, 0 < P x + √(P x ^ 2 - q ^ 2 + δ ^ 2) := fun x hx ↦
      add_pos_of_nonneg_of_pos (hq₀.trans (hq x hx)) (Real.sqrt_pos.mpr (hR x hx))
    have hK : ∀ x ∈ Icc a b, HasDerivWithinAt
        (fun y ↦ Real.log (P y + √(P y ^ 2 - q ^ 2 + δ ^ 2)) + ∫ s in a..y, m' s)
        (P' x / √(P x ^ 2 - q ^ 2 + δ ^ 2) + m' x) (Icc a b) x := by
      intro x hx
      have hr := Real.sqrt_pos.mpr (hR x hx)
      have hs := hS x hx
      have h₁ := ((((hP x hx).pow 2).sub_const (q ^ 2)).add_const (δ ^ 2)).sqrt (hR x hx).ne'
      have h₂ := ((hP x hx).add h₁).log hs.ne'
      have h₃ := (hc.integral_hasStrictDerivAt a x).hasDerivAt.hasDerivWithinAt (s := Icc a b)
      convert h₂.add h₃ using 2
      simp only [Pi.add_apply, Pi.pow_apply]
      field_simp
      ring
    have hmono : MonotoneOn
        (fun y ↦ Real.log (P y + √(P y ^ 2 - q ^ 2 + δ ^ 2)) + ∫ s in a..y, m' s) (Icc a b) := by
      have hi : ∀ x ∈ interior (Icc a b), HasDerivAt
          (fun y ↦ Real.log (P y + √(P y ^ 2 - q ^ 2 + δ ^ 2)) + ∫ s in a..y, m' s)
          (P' x / √(P x ^ 2 - q ^ 2 + δ ^ 2) + m' x) x := fun x hx ↦
        (hK x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (fun x hx ↦ (hK x hx).continuousWithinAt)
        (fun x hx ↦ (hi x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
      have hx' := interior_subset hx
      have hr := Real.sqrt_pos.mpr (hR x hx')
      rw [(hi x hx).deriv, hmm x hx']
      have h₁ : √(P x ^ 2 - q ^ 2) ≤ √(P x ^ 2 - q ^ 2 + δ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have h₂ : |P' x| ≤ m x * √(P x ^ 2 - q ^ 2 + δ ^ 2) :=
        (hb x hx').trans (mul_le_mul_of_nonneg_left h₁ (hm₀ x hx'))
      have h₃ : -(m x) ≤ P' x / √(P x ^ 2 - q ^ 2 + δ ^ 2) := by
        rw [le_div_iff₀ hr]
        linarith [neg_abs_le (P' x)]
      linarith
    have h := hmono ha hb' hab
    simp only [intervalIntegral.integral_same, add_zero, hint, hend, sub_self, zero_add,
      Real.sqrt_sq hδ.le] at h
    have h' := Real.exp_le_exp.mpr h
    rw [Real.exp_add, Real.exp_log (hS a ha), Real.exp_log (by positivity), mul_comm] at h'
    have h₁ : √(P a ^ 2 - q ^ 2) ≤ √(P a ^ 2 - q ^ 2 + δ ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hE := Real.exp_pos (∫ x in a..b, m x)
  have h := key (ε / Real.exp (∫ x in a..b, m x)) (by positivity)
  rwa [mul_add, mul_div_cancel₀ _ hE.ne'] at h

/-- Lower bound on the transmission through a smooth profile at any frequency. For a solution
with no wave coming in at `b`, the transmitted flux fraction `|A b|² / |A a|²` is at least
`sech² (½ ∫ |(log Z)'|)`. For `ω ≠ 0` this is, by `wave_flux`, the ratio of the
wave fluxes `Im (conj f · J)` carried by the right mover at `b` and at `a`. -/
theorem sech_sq_le_movers (hab : a ≤ b) (hZ : ∀ x ∈ Icc a b, 0 < Z x)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt Z (Z' x) (Icc a b) x)
    (hc : ContinuousOn Z' (Icc a b)) (h : IsMovers Z Z' ω a b A B) (hB : B b = 0)
    (hA : A a ≠ 0) :
    1 / Real.cosh ((∫ x in a..b, |Z' x / Z x|) / 2) ^ 2 ≤ ‖A b‖ ^ 2 / ‖A a‖ ^ 2 := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hflux : ∀ x ∈ Icc a b, ‖A x‖ ^ 2 - ‖B x‖ ^ 2 = ‖A b‖ ^ 2 := fun x hx ↦ by
    rw [movers_flux h hx, ← movers_flux h hb, hB]
    simp
  have hm : ContinuousOn (fun x ↦ |Z' x / Z x|) (Icc a b) :=
    (hc.div (fun x hx ↦ (hd x hx).continuousWithinAt) fun x hx ↦ (hZ x hx).ne').abs
  have hsq : ∀ x ∈ Icc a b, √((‖A x‖ ^ 2 + ‖B x‖ ^ 2) ^ 2 - (‖A b‖ ^ 2) ^ 2) =
      2 * (‖A x‖ * ‖B x‖) := fun x hx ↦ by
    rw [← hflux x hx, show (‖A x‖ ^ 2 + ‖B x‖ ^ 2) ^ 2 - (‖A x‖ ^ 2 - ‖B x‖ ^ 2) ^ 2 =
      (2 * (‖A x‖ * ‖B x‖)) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hg := growth (P := fun x ↦ ‖A x‖ ^ 2 + ‖B x‖ ^ 2) hab
    (fun x hx ↦ (movers_norm_sq h hx).1.add (movers_norm_sq h hx).2) hm
    (fun _ _ ↦ abs_nonneg _) (sq_nonneg ‖A b‖)
    (fun x hx ↦ by nlinarith [hflux x hx, sq_nonneg ‖B x‖])
    (fun x hx ↦ by
      rw [hsq x hx, ← mul_add, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h₁ := Complex.abs_re_le_norm (conj (A x) * B x)
      rw [norm_mul, Complex.norm_conj] at h₁
      rw [← two_mul, abs_mul, abs_two]
      linarith)
    (by simp [hB])
  rw [hsq a ha] at hg
  set S := ∫ x in a..b, |Z' x / Z x|
  have hE := Real.exp_pos (S / 2)
  have hE₂ : Real.exp S = Real.exp (S / 2) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hu : ‖A a‖ + ‖B a‖ ≤ Real.exp (S / 2) * ‖A b‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, ← hE₂]
    linarith
  have hAa : 0 < ‖A a‖ := norm_pos_iff.mpr hA
  have hk : 0 < ‖A b‖ := by
    by_contra hn
    have h₀ : ‖A b‖ = 0 := le_antisymm (not_lt.mp hn) (norm_nonneg _)
    rw [h₀, mul_zero] at hu
    linarith [norm_nonneg (B a)]
  have hv := hflux a ha
  have hcosh : ‖A a‖ ≤ Real.cosh (S / 2) * ‖A b‖ := by
    rw [Real.cosh_eq, Real.exp_neg]
    set E := Real.exp (S / 2)
    set u := ‖A a‖ + ‖B a‖ with hu'
    have hku : ‖A b‖ ≤ u := by nlinarith [norm_nonneg (B a)]
    have hup : 0 < u := hk.trans_le hku
    have e₁ : ‖A a‖ = (u + ‖A b‖ ^ 2 / u) / 2 := by
      rw [← hv]
      field_simp
      rw [hu']
      ring
    rw [e₁]
    have h₁ : 0 ≤ (E * ‖A b‖ - u) * (E * u - ‖A b‖) := by
      refine mul_nonneg (by linarith) ?_
      have : ‖A b‖ ≤ E * ‖A b‖ := hku.trans hu
      nlinarith
    have h₂ : u + ‖A b‖ ^ 2 / u ≤ (E + E⁻¹) * ‖A b‖ := by
      rw [← sub_nonneg]
      have : (E + E⁻¹) * ‖A b‖ - (u + ‖A b‖ ^ 2 / u) =
          (E * ‖A b‖ - u) * (E * u - ‖A b‖) / (E * u) := by
        field_simp
        ring
      rw [this]
      positivity
    linarith
  have hC := Real.cosh_pos (S / 2)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ hAa.le (by linarith) 2

/-- At zero frequency a smooth profile transmits the single-step value of its end impedances,
whatever lies in between. At `ω = 0` the mover equations are taken as the definition of the
problem: the relation to the wave equation in `isMovers_of_wave` needs `ω ≠ 0`, and the mover
equations are its formal limit. On a finite interval, and for continuously differentiable `Z`, the
transmission converges to this value as `ω → 0`: `PhononWaveEquation.tendsto_transmission`. -/
theorem movers_zero (hab : a ≤ b) (hZ : ∀ x ∈ Icc a b, 0 < Z x)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt Z (Z' x) (Icc a b) x)
    (h : IsMovers Z Z' 0 a b A B) (hB : B b = 0) (hA : A a ≠ 0) :
    ‖A b‖ ^ 2 / ‖A a‖ ^ 2 = transmission (Z a) (Z b) := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hq : ∀ x ∈ Icc a b, HasDerivWithinAt (fun y ↦ (√(Z y) : ℂ))
      ((Z' x / (2 * √(Z x)) : ℝ) : ℂ) (Icc a b) x := fun x hx ↦
    ((hd x hx).sqrt (hZ x hx).ne').ofReal_comp
  have hq₀ : ∀ x ∈ Icc a b, (√(Z x) : ℂ) ≠ 0 := fun x hx ↦ by
    exact_mod_cast (Real.sqrt_pos.mpr (hZ x hx)).ne'
  have e : ∀ x ∈ Icc a b, (Z x : ℂ) = (√(Z x) : ℂ) ^ 2 := fun x hx ↦ by
    exact_mod_cast (Real.sq_sqrt (hZ x hx).le).symm
  have h₁ := eq_end_of_deriv_zero (g := fun y ↦ (A y + B y) / (√(Z y) : ℂ)) (fun x hx ↦ by
    have hz := hq₀ x hx
    convert ((h x hx).1.add (h x hx).2).div (hq x hx) hz using 1
    push_cast
    rw [e x hx]
    field_simp
    simp only [Pi.add_apply]
    ring) b hb
  have h₂ := eq_end_of_deriv_zero (g := fun y ↦ (√(Z y) : ℂ) * (A y - B y)) (fun x hx ↦ by
    have hz := hq₀ x hx
    convert (hq x hx).mul ((h x hx).1.sub (h x hx).2) using 1
    push_cast
    rw [e x hx]
    field_simp
    simp only [Pi.sub_apply]
    ring) b hb
  simp only [hB, add_zero, sub_zero] at h₁ h₂
  have hza := hq₀ a ha
  have hzb := hq₀ b hb
  have h₃ : (2 * √(Z a) * √(Z b) : ℂ) * A a = ((Z a + Z b : ℝ) : ℂ) * A b := by
    push_cast
    rw [e a ha, e b hb]
    rw [div_eq_div_iff hzb hza] at h₁
    linear_combination (-(√(Z a) : ℂ)) * h₁ - (√(Z b) : ℂ) * h₂
  have hs := add_pos (hZ a ha) (hZ b hb)
  have h₄ := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) h₃
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat, mul_pow,
    sq_abs, Real.sq_sqrt (hZ a ha).le, Real.sq_sqrt (hZ b hb).le] at h₄
  have hAa : 0 < ‖A a‖ := norm_pos_iff.mpr hA
  unfold transmission
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linarith

/-- An explicit solution of the mover equations at zero frequency with no wave coming in at
`b`. As in `movers_zero`, the mover equations are the definition of the problem at `ω = 0`. -/
theorem exists_movers_zero (hab : a ≤ b) (hZ : ∀ x ∈ Icc a b, 0 < Z x)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt Z (Z' x) (Icc a b) x) :
    ∃ A B : ℝ → ℂ, IsMovers Z Z' 0 a b A B ∧ B b = 0 ∧ A a ≠ 0 := by
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hqb := Real.sqrt_pos.mpr (hZ b hb)
  refine ⟨fun x ↦ ((√(Z x) / √(Z b) + √(Z b) / √(Z x) : ℝ) : ℂ),
    fun x ↦ ((√(Z x) / √(Z b) - √(Z b) / √(Z x) : ℝ) : ℂ), fun x hx ↦ ?_, ?_, ?_⟩
  · have hz := hZ x hx
    have hq := Real.sqrt_pos.mpr hz
    have hs := (hd x hx).sqrt hz.ne'
    have h₁ := hs.div_const √(Z b)
    have h₂ := (hasDerivWithinAt_const x (Icc a b) √(Z b)).div hs hq.ne'
    have e := Real.sq_sqrt hz.le
    constructor
    · convert (h₁.add h₂).ofReal_comp using 1
      rw [Complex.ofReal_zero, mul_zero, zero_mul, zero_add, ← Complex.ofReal_mul]
      congr 1
      rw [← e, Real.sqrt_sq hq.le]
      field_simp
      ring
    · convert (h₁.sub h₂).ofReal_comp using 1
      rw [Complex.ofReal_zero, mul_zero, neg_zero, zero_mul, zero_add, ← Complex.ofReal_mul]
      congr 1
      rw [← e, Real.sqrt_sq hq.le]
      field_simp
      ring
  · simp [hqb.ne']
  · have hqa := Real.sqrt_pos.mpr (hZ a ha)
    exact Complex.ofReal_ne_zero.mpr
      (by positivity : 0 < √(Z a) / √(Z b) + √(Z b) / √(Z a)).ne'

private theorem integral_abs_log_deriv (hab : a < b) (hZ : ∀ x ∈ Icc a b, 0 < Z x)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt Z (Z' x) (Icc a b) x)
    (hc : ContinuousOn Z' (Icc a b))
    (hm : MonotoneOn Z (Icc a b) ∨ AntitoneOn Z (Icc a b)) :
    ∫ x in a..b, |Z' x / Z x| = |Real.log (Z b) - Real.log (Z a)| := by
  have hcq : ContinuousOn (fun x ↦ Z' x / Z x) (Icc a b) :=
    hc.div (fun x hx ↦ (hd x hx).continuousWithinAt) fun x hx ↦ (hZ x hx).ne'
  have hi : ∫ x in a..b, Z' x / Z x = Real.log (Z b) - Real.log (Z a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (f := fun x ↦ Real.log (Z x))
      (fun x hx ↦ ((hd x hx).log (hZ x hx).ne').continuousWithinAt) (fun x hx ↦ ?_)
      (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab.le]))
    have hx' := Ioo_subset_Icc_self hx
    exact ((hd x hx').log (hZ x hx').ne').hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hu := uniqueDiffOn_Icc hab
  rcases hm with hm | hm
  · have hs : ∀ x ∈ uIcc a b, |Z' x / Z x| = Z' x / Z x := fun x hx ↦ by
      rw [uIcc_of_le hab.le] at hx
      have h₀ : 0 ≤ Z' x := (hd x hx).derivWithin (hu x hx) ▸ hm.derivWithin_nonneg
      exact abs_of_nonneg (div_nonneg h₀ (hZ x hx).le)
    rw [intervalIntegral.integral_congr hs, hi, abs_of_nonneg]
    have ha := left_mem_Icc.mpr hab.le
    have hb := right_mem_Icc.mpr hab.le
    exact sub_nonneg.mpr (Real.log_le_log (hZ a ha) (hm ha hb hab.le))
  · have hs : ∀ x ∈ uIcc a b, |Z' x / Z x| = -(Z' x / Z x) := fun x hx ↦ by
      rw [uIcc_of_le hab.le] at hx
      have h₀ : Z' x ≤ 0 := (hd x hx).derivWithin (hu x hx) ▸ hm.derivWithin_nonpos
      exact abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg h₀ (hZ x hx).le)
    rw [intervalIntegral.integral_congr hs, intervalIntegral.integral_neg, hi, abs_of_nonpos]
    have ha := left_mem_Icc.mpr hab.le
    have hb := right_mem_Icc.mpr hab.le
    exact sub_nonpos.mpr (Real.log_le_log (hZ b hb) (hm ha hb hab.le))

/-- For a smooth monotone impedance profile the single-step value of the end impedances is the
smallest transmitted flux fraction over all frequencies and all solutions with no wave coming
in at `b`. It is attained at zero frequency, and by `movers_zero` by every such solution. The
frequency `ω = 0` is included through the mover equations, which are the definition there. -/
theorem isLeast_transmission_movers (hab : a < b) (hZ : ∀ x ∈ Icc a b, 0 < Z x)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt Z (Z' x) (Icc a b) x)
    (hc : ContinuousOn Z' (Icc a b))
    (hm : MonotoneOn Z (Icc a b) ∨ AntitoneOn Z (Icc a b)) :
    IsLeast {Γ : ℝ | ∃ (ω : ℝ) (A B : ℝ → ℂ), IsMovers Z Z' ω a b A B ∧ B b = 0 ∧ A a ≠ 0 ∧
      Γ = ‖A b‖ ^ 2 / ‖A a‖ ^ 2} (transmission (Z a) (Z b)) := by
  constructor
  · obtain ⟨A, B, h, hB, hA⟩ := exists_movers_zero hab.le hZ hd
    exact ⟨0, A, B, h, hB, hA, (movers_zero hab.le hZ hd h hB hA).symm⟩
  · rintro _ ⟨ω, A, B, h, hB, hA, rfl⟩
    have h₁ := sech_sq_le_movers hab.le hZ hd hc h hB hA
    rwa [integral_abs_log_deriv hab hZ hd hc hm, ← abs_two, ← abs_div, Real.cosh_abs,
      ← halfLogStep, sech_sq_halfLogStep (hZ a (left_mem_Icc.mpr hab.le))
        (hZ b (right_mem_Icc.mpr hab.le))] at h₁

/-- Occupation outside a smooth monotone profile with vacuum arriving from the lead: at every
frequency it lies between `Γ₀ N` and `N`, where `Γ₀` is the single-step value. -/
theorem occupationOut_movers_bounds (hab : a < b) (hZ : ∀ x ∈ Icc a b, 0 < Z x)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt Z (Z' x) (Icc a b) x)
    (hc : ContinuousOn Z' (Icc a b))
    (hm : MonotoneOn Z (Icc a b) ∨ AntitoneOn Z (Icc a b)) (h : IsMovers Z Z' ω a b A B)
    (hB : B b = 0) (hA : A a ≠ 0) {N : ℝ} (hN : 0 ≤ N) :
    transmission (Z a) (Z b) * N ≤ occupationOut (‖A b‖ ^ 2 / ‖A a‖ ^ 2) N 0 ∧
      occupationOut (‖A b‖ ^ 2 / ‖A a‖ ^ 2) N 0 ≤ N := by
  have h₁ := (isLeast_transmission_movers hab hZ hd hc hm).2 ⟨ω, A, B, h, hB, hA, rfl⟩
  have h₂ : ‖A b‖ ^ 2 / ‖A a‖ ^ 2 ≤ 1 := by
    have hf := movers_flux h (right_mem_Icc.mpr hab.le)
    rw [hB, norm_zero] at hf
    rw [div_le_one (pow_pos (norm_pos_iff.mpr hA) 2)]
    nlinarith [sq_nonneg ‖B a‖]
  rw [occupationOut, mul_zero, add_zero]
  exact ⟨mul_le_mul_of_nonneg_right h₁ hN, mul_le_of_le_one_left hN h₂⟩

/-- Solutions of `y' = f x y` on `[a, b]` with prescribed value at `b`, for a field that is
globally Lipschitz in `y`, vanishes at `y = 0` and is continuous in `x`. -/
private theorem exists_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E → E} {K : NNReal} (hK : 0 < K)
    (hl : ∀ x ∈ Icc a b, LipschitzWith K (f x)) (h₀ : ∀ x ∈ Icc a b, f x 0 = 0)
    (hc : ∀ y, ContinuousOn (fun x ↦ f x y) (Icc a b)) (v : E) (hab : a ≤ b) :
    ∃ y : ℝ → E, y b = v ∧ ∀ x ∈ Icc a b, HasDerivWithinAt y (f x (y x)) (Icc a b) x := by
  have hK' : (0 : ℝ) < K := hK
  -- One step of length at most `1 / (2 K)`.
  have step : ∀ c d, a ≤ c → c ≤ d → d ≤ b → d - c ≤ 1 / (2 * K) → ∀ w : E,
      ∃ y : ℝ → E, y d = w ∧ ∀ x ∈ Icc c d, HasDerivWithinAt y (f x (y x)) (Icc c d) x := by
    intro c d hac hcd hdb hs w
    have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
    have hPL : IsPicardLindelof f (⟨d, right_mem_Icc.mpr hcd⟩ : Icc c d) w ‖w‖₊ 0
        (K * (2 * ‖w‖₊)) K := by
      refine ⟨fun t ht ↦ (hl t (hsub ht)).lipschitzOnWith, fun x _ ↦ (hc x).mono hsub, ?_, ?_⟩
      · intro t ht x hx
        have h₁ := (hl t (hsub ht)).dist_le_mul x 0
        rw [h₀ t (hsub ht), dist_zero_right, dist_zero_right] at h₁
        have h₂ : ‖x‖ ≤ 2 * ‖w‖ := by
          have h₃ := norm_le_norm_add_norm_sub' x w
          rw [Metric.mem_closedBall, dist_eq_norm, coe_nnNorm] at hx
          linarith
        refine h₁.trans ?_
        push_cast
        gcongr
      · simp only [sub_self, NNReal.coe_zero, sub_zero, NNReal.coe_mul, NNReal.coe_ofNat,
          coe_nnNorm]
        rw [max_eq_right (sub_nonneg.mpr hcd)]
        rw [le_div_iff₀ (by positivity)] at hs
        nlinarith [norm_nonneg w]
    exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  -- Iterate the step, gluing at the left end.
  have iter : ∀ n : ℕ, ∀ c ∈ Icc a b, b - c ≤ n * (1 / (2 * K)) →
      ∃ y : ℝ → E, y b = v ∧ ∀ x ∈ Icc c b, HasDerivWithinAt y (f x (y x)) (Icc c b) x := by
    intro n
    induction n with
    | zero =>
      intro c hc' hn
      have hcb : c = b := le_antisymm hc'.2 (by simpa using hn)
      subst hcb
      exact step c c hc'.1 le_rfl le_rfl (by rw [sub_self]; positivity) v
    | succ n ih =>
      intro c hc' hn
      have hh : 0 < 1 / (2 * (K : ℝ)) := by positivity
      by_cases hcase : b - c ≤ 1 / (2 * K)
      · exact step c b hc'.1 hc'.2 le_rfl hcase v
      · set d := c + 1 / (2 * K) with hd
        have hcd : c ≤ d := by linarith
        have hdb : d ≤ b := by linarith [not_le.mp hcase]
        obtain ⟨y₂, hy₂, hD₂⟩ := ih d ⟨hc'.1.trans hcd, hdb⟩ (by
          push_cast at hn
          linarith)
        obtain ⟨y₁, hy₁, hD₁⟩ := step c d hc'.1 hcd hdb (by linarith) (y₂ d)
        let y : ℝ → E := fun x ↦ if x ≤ d then y₁ x else y₂ x
        have e₁ : ∀ x ∈ Icc c d, y x = y₁ x := fun x hx ↦ ite_eq_left hx.2
        have e₂ : ∀ x ∈ Icc d b, y x = y₂ x := fun x hx ↦ by
          rcases hx.1.eq_or_lt with h | h
          · rw [← h]
            exact (ite_eq_left le_rfl).trans hy₁
          · exact ite_eq_right (not_le.mpr h)
        refine ⟨y, by rw [e₂ b (right_mem_Icc.mpr hdb), hy₂], fun x hx ↦ ?_⟩
        rw [← Icc_union_Icc_eq_Icc hcd hdb]
        have g₁ : HasDerivWithinAt y (f x (y x)) (Icc c d) x := by
          by_cases hx' : x ∈ Icc c d
          · rw [e₁ x hx']
            exact (hD₁ x hx').congr e₁ (e₁ x hx')
          · exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
              (HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq]))
        have g₂ : HasDerivWithinAt y (f x (y x)) (Icc d b) x := by
          by_cases hx' : x ∈ Icc d b
          · rw [e₂ x hx']
            exact (hD₂ x hx').congr e₂ (e₂ x hx')
          · exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
              (HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq]))
        exact g₁.union g₂
  obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / (1 / (2 * (K : ℝ))))
  exact iter n a (left_mem_Icc.mpr hab) ((div_le_iff₀ (by positivity)).mp hn)

/-- At every frequency there is a solution with no wave coming in at `b` and incoming wave at
`a`, so the bounds above are about existing solutions. -/
theorem exists_movers (ω : ℝ) (hab : a ≤ b) (hZ : ∀ x ∈ Icc a b, 0 < Z x)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt Z (Z' x) (Icc a b) x)
    (hc : ContinuousOn Z' (Icc a b)) :
    ∃ A B : ℝ → ℂ, IsMovers Z Z' ω a b A B ∧ B b = 0 ∧ A a ≠ 0 := by
  have hg : ContinuousOn (fun x ↦ Z' x / Z x / 2) (Icc a b) :=
    (hc.div (fun x hx ↦ (hd x hx).continuousWithinAt) fun x hx ↦ (hZ x hx).ne').div_const 2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let f : ℝ → ℂ × ℂ → ℂ × ℂ := fun x y ↦
    (Complex.I * ω * y.1 + ((Z' x / Z x / 2 : ℝ) : ℂ) * y.2,
      -(Complex.I * ω) * y.2 + ((Z' x / Z x / 2 : ℝ) : ℂ) * y.1)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC a (left_mem_Icc.mpr hab))
  let K : NNReal := ⟨|ω| + C + 1, by positivity⟩
  have hbd : ∀ x ∈ Icc a b, ∀ z : ℂ × ℂ,
      ‖Complex.I * ω * z.1 + ((Z' x / Z x / 2 : ℝ) : ℂ) * z.2‖ ≤ (|ω| + C + 1) * ‖z‖ ∧
      ‖-(Complex.I * ω) * z.2 + ((Z' x / Z x / 2 : ℝ) : ℂ) * z.1‖ ≤ (|ω| + C + 1) * ‖z‖ := by
    intro x hx z
    have h₁ := norm_fst_le z
    have h₂ := norm_snd_le z
    have h₃ := hC x hx
    have h₄ := norm_nonneg z
    constructor
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs ω]
      have h₅ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg ω)
      have h₆ := mul_le_mul h₃ h₂ (norm_nonneg _) hC₀
      linarith
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs ω]
      have h₅ := mul_le_mul_of_nonneg_left h₂ (abs_nonneg ω)
      have h₆ := mul_le_mul h₃ h₁ (norm_nonneg _) hC₀
      linarith
  have hl : ∀ x ∈ Icc a b, LipschitzWith K (f x) := by
    intro x hx
    refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h := hbd x hx (y - z)
    refine max_le ?_ ?_
    · refine le_trans (le_of_eq ?_) h.1
      congr 1
      simp only [f, Prod.fst_sub, Prod.snd_sub]
      ring
    · refine le_trans (le_of_eq ?_) h.2
      congr 1
      simp only [f, Prod.fst_sub, Prod.snd_sub]
      ring
  have hgc : ContinuousOn (fun x ↦ ((Z' x / Z x / 2 : ℝ) : ℂ)) (Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hg
  obtain ⟨y, hyb, hy⟩ := exists_solution (f := f) (K := K)
    (show (0 : ℝ) < |ω| + C + 1 by positivity) hl (fun x _ ↦ by simp [f])
    (fun y ↦ (continuousOn_const.add (hgc.mul continuousOn_const)).prodMk
      (continuousOn_const.add (hgc.mul continuousOn_const))) ((1, 0) : ℂ × ℂ) hab
  have hm : IsMovers Z Z' ω a b (fun x ↦ (y x).1) (fun x ↦ (y x).2) := by
    intro x hx
    have h₁ := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt x (hy x hx)
    have h₂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt x (hy x hx)
    exact ⟨h₁, h₂⟩
  refine ⟨_, _, hm, by simp [hyb], fun h₀ ↦ ?_⟩
  have h := movers_flux hm (right_mem_Icc.mpr hab)
  simp only [hyb, h₀, norm_one, norm_zero] at h
  nlinarith [sq_nonneg ‖(y a).2‖]

/-- At every frequency the wave equation itself has a solution `f` with current `J = Z f'` that
is nonzero and purely outgoing at `b`, where `J = i ω Z f`. For `ω = 0` the condition is `J b = 0`
and the solution is constant. -/
theorem exists_wave (ω : ℝ) (hab : a ≤ b) (hZ : ∀ x ∈ Icc a b, 0 < Z x)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt Z (Z' x) (Icc a b) x)
    (hc : ContinuousOn Z' (Icc a b)) :
    ∃ f J : ℝ → ℂ, (∀ x ∈ Icc a b, HasDerivWithinAt f (J x / Z x) (Icc a b) x) ∧
      (∀ x ∈ Icc a b, HasDerivWithinAt J (-(ω : ℂ) ^ 2 * Z x * f x) (Icc a b) x) ∧
      J b = Complex.I * ω * Z b * f b ∧ f b ≠ 0 := by
  obtain ⟨A, B, h, hB, hA⟩ := exists_movers ω hab hZ hd hc
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hq₀ : (√(Z b) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (hZ b hb)).ne'
  have e : (Z b : ℂ) = (√(Z b) : ℂ) ^ 2 := by exact_mod_cast (Real.sq_sqrt (hZ b hb).le).symm
  have hAb : A b ≠ 0 := by
    intro h₀
    have h₁ := sech_sq_le_movers hab hZ hd hc h hB hA
    rw [h₀, norm_zero, zero_pow two_ne_zero, zero_div] at h₁
    have h₂ := Real.cosh_pos ((∫ x in a..b, |Z' x / Z x|) / 2)
    exact absurd h₁ (not_le.mpr (by positivity))
  refine ⟨_, _, fun x hx ↦ (wave_of_isMovers hZ hd h hx).1,
    fun x hx ↦ (wave_of_isMovers hZ hd h hx).2, ?_, ?_⟩
  · rw [hB, e]
    field_simp
    ring
  · rw [hB, add_zero]
    exact div_ne_zero hAb hq₀

end Smooth

end SKEFTHawking.LayeredTransmission
