import SKEFTHawking.DKMBootstrap.BECResponseTail
import SKEFTHawking.QuantumNetwork.FiniteGibbsClock
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Temperature limits and an excitation ceiling from noise, response and the first moment

For a Hermitian observable `ρ` in an equilibrium Gibbs state with populations
`p_j`, energies `E_j` and intensities `I_jk = |ρ_jk|²`, all sums running over
ordered pairs, the normalizations are

* `S = ∑ p_j I_jk - ⟨ρ⟩²`,
* `χ = ∑_{E_j ≠ E_k} (p_j - p_k) I_jk/(E_k - E_j) + β (∑_{E_j = E_k} p_j I_jk - ⟨ρ⟩²)`,
* `m₁ = ∑ p_j (E_k - E_j) I_jk = ½⟨[ρ, [H, ρ]]⟩`, so that
  `∑ (p_j - p_k)(E_k - E_j) I_jk = 2m₁`. This `2m₁` is the total of
  `BECResponseTail.firstMoment` over upward pairs.

With `ε = √(2m₁/χ)` the bounds are `χ/β ≤ S ≤ (χε/2) coth(βε/2)`. The left one
caps the temperature and the right one, when `S > χε/2`, bounds it below.

At positive temperature, if `χ' > 0`, some transition driven by `ρ` has energy at
most `√(2 m₁/χ')`, with `χ'` the unequal-energy part of `χ`. The full `χ` can fail
there, because its equal-energy term adds weight at zero gap
(`full_response_ceiling_fails`). For a nondegenerate ground state the two agree
and the ceiling is `ε ≤ m₁/S`. The bound is on a transition energy, not on an
energy above the ground state. `StaticGapCeiling` gives the smaller ground-state
ceiling `2S/χ`, which does not use the first moment. For a thermal state `S` also
contains `coth(βΔ/2)`, and the order of the three numbers can reverse; the results
there are for the ground state only.

The response `χ` is defined by its spectral sum. That it is the derivative of
`⟨ρ⟩` with respect to a conjugate field is not proved here. The wall-sector
result assumes the interacting eigenbasis and the form premises of
`BECResponseTail`; they are not proved here. `WallSectorExample` constructs them
for one free particle between Dirichlet walls, and for no interacting case.

The results hold in equilibrium only. The ceiling is not a dispersion relation
or a lifetime, and nothing here concerns a Hawking temperature. The
inequalities are standard. The ceiling `m₁/S` is Feynman's (1954);
`√(2 m₁/χ)` is the standard sharper sum-rule form. The finite-temperature noise
bounds are those of Falk and Bruch (1969) and Dyson, Lieb and Simon (1978).
No novelty is claimed.
-/

namespace SKEFTHawking.DKMBootstrap.SumRuleThermometer

noncomputable section

variable {ι : Type*}

/-! ## The function √u coth √u -/

/-- The function `√u coth √u` on the half line, with its limit value one at zero. -/
def thermalShape (u : ℝ) : ℝ := if u = 0 then 1 else √u * Real.coth √u

@[simp] theorem thermalShape_zero : thermalShape 0 = 1 := ite_eq_left rfl

/-- Squared imaginary pole positions of the hyperbolic cotangent. -/
private def pole (n : ℕ) : ℝ := (Real.pi * (n + 1)) ^ 2

private theorem pole_pos (n : ℕ) : 0 < pole n := by
  unfold pole
  positivity

private theorem summable_two_div_pole : Summable (fun n ↦ 2 / pole n) := by
  have h := ((summable_nat_add_iff 1).2
    (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))).mul_left (2 / Real.pi ^ 2)
  refine h.congr fun n ↦ ?_
  unfold pole
  push_cast
  field_simp

private theorem summable_pole_term {u : ℝ} (hu : 0 ≤ u) :
    Summable (fun n ↦ 2 * u / (u + pole n)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    (summable_two_div_pole.mul_left u)
  · have := pole_pos n
    positivity
  · have := pole_pos n
    rw [mul_div_assoc', mul_comm u 2]
    exact div_le_div_of_nonneg_left (by positivity) this (by linarith)

/-- Partial fractions of the hyperbolic cotangent, from the cotangent series. -/
private theorem mul_coth_eq {x : ℝ} (hx : 0 < x) :
    x * Real.coth x = 1 + ∑' n, 2 * x ^ 2 / (x ^ 2 + pole n) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  let z : ℂ := ((x / Real.pi : ℝ) : ℂ) * Complex.I
  have hzim : z.im = x / Real.pi := by simp [z]
  have hz : z ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    have := congrArg Complex.im hn
    rw [hzim] at this
    simp only [Complex.intCast_im] at this
    exact (div_pos hx Real.pi_pos).ne this
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_im] at hzim
    exact (div_pos hx Real.pi_pos).ne hzim
  have hpz : (Real.pi : ℂ) * z = x * Complex.I := by
    simp only [z]
    push_cast
    field_simp
  have hz2 : z ^ 2 = -((x : ℂ) ^ 2 / (Real.pi : ℂ) ^ 2) := by
    simp only [z, mul_pow, Complex.I_sq]
    push_cast
    ring
  have h := congrArg (z * ·) (cot_series_rep' hz)
  simp only [← tsum_mul_left] at h
  have hterm (n : ℕ) : z * (1 / (z - (n + 1)) + 1 / (z + (n + 1))) =
      ((2 * x ^ 2 / (x ^ 2 + pole n) : ℝ) : ℂ) := by
    have h1 : z - (n + 1) ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp only [Complex.sub_im, hzim, Complex.add_im, Complex.natCast_im, Complex.one_im,
        add_zero, sub_zero, Complex.zero_im] at this
      exact (div_pos hx Real.pi_pos).ne' this
    have h2 : z + (n + 1) ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp only [hzim, Complex.add_im, Complex.natCast_im, Complex.one_im,
        add_zero, Complex.zero_im] at this
      exact (div_pos hx Real.pi_pos).ne' this
    have h3 : ((x : ℂ) ^ 2 + (Real.pi * (n + 1)) ^ 2) ≠ 0 := by
      have : (0 : ℝ) < x ^ 2 + (Real.pi * (n + 1)) ^ 2 := by positivity
      exact_mod_cast this.ne'
    have h4 : z * (1 / (z - (n + 1)) + 1 / (z + (n + 1))) =
        2 * z ^ 2 / (z ^ 2 - (n + 1) ^ 2) := by
      have : z ^ 2 - (n + 1) ^ 2 ≠ 0 := by
        rw [sq_sub_sq]
        exact mul_ne_zero h2 h1
      rw [div_add_div _ _ h1 h2, mul_div_assoc', div_eq_div_iff (mul_ne_zero h1 h2) this]
      ring
    have h5 : -((x : ℂ) ^ 2 / (Real.pi : ℂ) ^ 2) - (n + 1) ^ 2 ≠ 0 := by
      have : -((x : ℂ) ^ 2 / (Real.pi : ℂ) ^ 2) - (n + 1) ^ 2 =
          -((x : ℂ) ^ 2 + (Real.pi * (n + 1)) ^ 2) / (Real.pi : ℂ) ^ 2 := by
        field_simp
        ring
      rw [this]
      exact div_ne_zero (neg_ne_zero.2 h3) (pow_ne_zero _ hpi)
    rw [h4, hz2]
    unfold pole
    push_cast
    rw [div_eq_div_iff h5 h3]
    field_simp
    ring
  simp only [hterm] at h
  rw [← Complex.ofReal_tsum, mul_sub, mul_one_div_cancel hz0, ← mul_assoc, mul_comm z, hpz,
    Complex.cot_mul_I, ← Complex.ofReal_coth] at h
  have hl : (x : ℂ) * Complex.I * (-(Real.coth x : ℂ) * Complex.I) - 1 =
      ((x * Real.coth x - 1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one]
    linear_combination (-(x : ℂ) * (Real.coth x : ℂ)) * Complex.I_sq
  rw [hl] at h
  have := Complex.ofReal_injective h
  linarith

/-- Partial-fraction form on the closed half line. -/
theorem thermalShape_eq_tsum {u : ℝ} (hu : 0 ≤ u) :
    thermalShape u = 1 + ∑' n : ℕ, 2 * u / (u + (Real.pi * (n + 1)) ^ 2) := by
  rcases hu.eq_or_lt with rfl | hpos
  · simp
  · rw [thermalShape, ite_eq_right hpos.ne', mul_coth_eq (Real.sqrt_pos.2 hpos), Real.sq_sqrt hu]
    rfl

private theorem thermalShape_eq_pole {u : ℝ} (hu : 0 ≤ u) :
    thermalShape u = 1 + ∑' n, 2 * u / (u + pole n) := thermalShape_eq_tsum hu

/-- The value is at least one. -/
theorem one_le_thermalShape {u : ℝ} (hu : 0 ≤ u) : 1 ≤ thermalShape u := by
  rw [thermalShape_eq_pole hu]
  have : 0 ≤ ∑' n, 2 * u / (u + pole n) := tsum_nonneg fun n ↦ by
    have := pole_pos n
    positivity
  linarith

/-- Every point of the closed half line, including zero, has a global affine
majorant of nonnegative slope that touches the graph there. -/
theorem thermalShape_support {u : ℝ} (hu : 0 ≤ u) :
    ∃ c, 0 ≤ c ∧ ∀ v, 0 ≤ v → thermalShape v ≤ thermalShape u + c * (v - u) := by
  have hc : Summable (fun n ↦ 2 * pole n / (u + pole n) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) summable_two_div_pole
    · have := pole_pos n
      positivity
    · have := pole_pos n
      rw [div_le_div_iff₀ (by positivity) this]
      nlinarith [mul_nonneg hu hu, mul_nonneg hu this.le]
  refine ⟨∑' n, 2 * pole n / (u + pole n) ^ 2, tsum_nonneg fun n ↦ ?_, fun v hv ↦ ?_⟩
  · have := pole_pos n
    positivity
  · rw [thermalShape_eq_pole hu, thermalShape_eq_pole hv, add_assoc, ← tsum_mul_right,
      ← (summable_pole_term hu).tsum_add (hc.mul_right _)]
    refine add_le_add le_rfl ((summable_pole_term hv).tsum_le_tsum (fun n ↦ ?_)
      ((summable_pole_term hu).add (hc.mul_right _)))
    have hp := pole_pos n
    have h : 2 * u / (u + pole n) + 2 * pole n / (u + pole n) ^ 2 * (v - u) -
        2 * v / (v + pole n) =
        2 * pole n * (v - u) ^ 2 / ((u + pole n) ^ 2 * (v + pole n)) := by
      have h1 : u + pole n ≠ 0 := by positivity
      have h2 : v + pole n ≠ 0 := by positivity
      field_simp
      ring
    have : 0 ≤ 2 * pole n * (v - u) ^ 2 / ((u + pole n) ^ 2 * (v + pole n)) := by positivity
    linarith

/-- `√u coth √u` is concave on the closed half line. -/
theorem thermalShape_concaveOn : ConcaveOn ℝ (Set.Ici 0) thermalShape := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ici, smul_eq_mul] at *
  obtain ⟨c, -, hc⟩ := thermalShape_support (u := a * x + b * y) (by positivity)
  have h1 := mul_le_mul_of_nonneg_left (hc x hx) ha
  have h2 := mul_le_mul_of_nonneg_left (hc y hy) hb
  have h3 : a * (thermalShape (a * x + b * y) + c * (x - (a * x + b * y))) +
      b * (thermalShape (a * x + b * y) + c * (y - (a * x + b * y))) =
      thermalShape (a * x + b * y) := by
    obtain rfl : b = 1 - a := by linarith
    ring
  linarith

/-- `√u coth √u` is nondecreasing on the closed half line. -/
theorem thermalShape_monotoneOn : MonotoneOn thermalShape (Set.Ici 0) := by
  intro x hx y hy hxy
  obtain ⟨c, hc, h⟩ := thermalShape_support hy
  have := h x hx
  nlinarith [mul_nonneg hc (sub_nonneg.2 hxy)]

/-! ## Weighted families of gaps -/

/-- The noise carried per unit weight by a gap, `Δ coth(βΔ/2)`, with value `2/β` at zero. -/
def noiseKernel (β Δ : ℝ) : ℝ := if Δ = 0 then 2 / β else Δ * Real.coth (β * Δ / 2)

@[simp] theorem noiseKernel_zero (β : ℝ) : noiseKernel β 0 = 2 / β := ite_eq_left rfl

theorem noiseKernel_of_ne {β Δ : ℝ} (h : Δ ≠ 0) :
    noiseKernel β Δ = Δ * Real.coth (β * Δ / 2) := ite_eq_right h

theorem noiseKernel_eq_shape {β : ℝ} (hβ : 0 < β) (Δ : ℝ) :
    noiseKernel β Δ = 2 / β * thermalShape ((β * Δ / 2) ^ 2) := by
  by_cases h : Δ = 0
  · simp [h]
  · have h' : β * Δ / 2 ≠ 0 := by positivity
    rw [noiseKernel_of_ne h, thermalShape, ite_eq_right (pow_ne_zero 2 h'), Real.sqrt_sq_eq_abs]
    have habs : |β * Δ / 2| * Real.coth |β * Δ / 2| = β * Δ / 2 * Real.coth (β * Δ / 2) := by
      rcases abs_cases (β * Δ / 2) with h | h <;> rw [h.1]
      rw [Real.coth_neg]
      ring
    rw [habs]
    field_simp

theorem noiseKernel_abs {β : ℝ} (hβ : 0 < β) (Δ : ℝ) :
    noiseKernel β |Δ| = noiseKernel β Δ := by
  rw [noiseKernel_eq_shape hβ, noiseKernel_eq_shape hβ,
    show (β * |Δ| / 2) ^ 2 = (β * Δ / 2) ^ 2 by rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]]

theorem noiseKernel_ge {β : ℝ} (hβ : 0 < β) (Δ : ℝ) : 2 / β ≤ noiseKernel β Δ := by
  rw [noiseKernel_eq_shape hβ]
  exact le_mul_of_one_le_right (by positivity) (one_le_thermalShape (sq_nonneg _))

theorem noiseKernel_mono {β : ℝ} (hβ : 0 < β) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    noiseKernel β x ≤ noiseKernel β y := by
  rw [noiseKernel_eq_shape hβ, noiseKernel_eq_shape hβ]
  refine mul_le_mul_of_nonneg_left (thermalShape_monotoneOn
    (Set.mem_Ici.2 (sq_nonneg _)) (Set.mem_Ici.2 (sq_nonneg _)) ?_)
    (by positivity)
  gcongr

/-- A summable weight with a summable second moment of the gap has summable noise. -/
theorem summable_noise {w Δ : ι → ℝ} {β χ m₁ : ℝ} (hβ : 0 < β) (hw : ∀ i, 0 ≤ w i)
    (hχ : HasSum w (χ / 2)) (hm : HasSum (fun i ↦ w i * Δ i ^ 2) m₁) :
    Summable (fun i ↦ w i * noiseKernel β (Δ i)) := by
  obtain ⟨c, -, hc⟩ := thermalShape_support le_rfl
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hw i)
    ((by positivity : 0 ≤ 2 / β).trans (noiseKernel_ge hβ _))) (fun i ↦ ?_)
    ((hχ.summable.mul_right (2 / β)).add (hm.summable.mul_right (c * β / 2)))
  have h := mul_le_mul_of_nonneg_left (hc ((β * Δ i / 2) ^ 2) (sq_nonneg _))
    (mul_nonneg (hw i) (by positivity : 0 ≤ 2 / β))
  rw [noiseKernel_eq_shape hβ]
  calc
    _ = w i * (2 / β) * thermalShape ((β * Δ i / 2) ^ 2) := by ring
    _ ≤ _ := h
    _ = _ := by
      rw [thermalShape_zero]
      field_simp
      ring

/-- Two-sided bound on the noise `S = ∑ w Δ coth(βΔ/2)` for a finite or infinite
family with `χ/2 = ∑ w` and `m₁ = ∑ w Δ²`. The right side is
`(χ/2) ε coth(βε/2)` at `ε = √(2m₁/χ)`, read as `χ/β` when `ε = 0`. -/
theorem noise_bounds {w Δ : ι → ℝ} {β χ m₁ S : ℝ} (hβ : 0 < β) (hw : ∀ i, 0 ≤ w i)
    (hχ : HasSum w (χ / 2)) (hm : HasSum (fun i ↦ w i * Δ i ^ 2) m₁)
    (hS : HasSum (fun i ↦ w i * noiseKernel β (Δ i)) S) :
    χ / β ≤ S ∧ S ≤ χ / 2 * noiseKernel β √(2 * m₁ / χ) := by
  have hχ0 : 0 ≤ χ := by
    have := hχ.nonneg hw
    linarith
  have hm0 : 0 ≤ m₁ := hm.nonneg fun i ↦ mul_nonneg (hw i) (sq_nonneg _)
  constructor
  · have h := hasSum_le (fun i ↦ mul_le_mul_of_nonneg_left (noiseKernel_ge hβ (Δ i)) (hw i))
      (hχ.mul_right (2 / β)) hS
    calc
      χ / β = χ / 2 * (2 / β) := by ring
      _ ≤ S := h
  · rcases hχ0.eq_or_lt with h0 | hpos
    · have hz : w = 0 := (hasSum_zero_iff_of_nonneg hw).1 (by simpa [← h0] using hχ)
      have : S = 0 := hS.unique (by simp [hz])
      simp [this, ← h0]
    · let ε := √(2 * m₁ / χ)
      have hε : ε ^ 2 = 2 * m₁ / χ := Real.sq_sqrt (by positivity)
      obtain ⟨c, -, hc⟩ := thermalShape_support (sq_nonneg (β * ε / 2))
      have hR : HasSum (fun i ↦ w i * (2 / β * thermalShape ((β * ε / 2) ^ 2) -
          c * β / 2 * ε ^ 2) + w i * Δ i ^ 2 * (c * β / 2))
          (χ / 2 * (2 / β * thermalShape ((β * ε / 2) ^ 2) - c * β / 2 * ε ^ 2) +
            m₁ * (c * β / 2)) := (hχ.mul_right _).add (hm.mul_right _)
      have h := hasSum_le (fun i ↦ ?_) hS hR
      · refine h.trans_eq ?_
        rw [← noiseKernel_eq_shape hβ, hε]
        field_simp
        ring
      · have h := mul_le_mul_of_nonneg_left (hc ((β * Δ i / 2) ^ 2) (sq_nonneg _))
          (mul_nonneg (hw i) (by positivity : 0 ≤ 2 / β))
        rw [noiseKernel_eq_shape hβ (Δ i)]
        calc
          _ = w i * (2 / β) * thermalShape ((β * Δ i / 2) ^ 2) := by ring
          _ ≤ _ := h
          _ = _ := by
            field_simp
            ring

/-- The upper bound written with the hyperbolic cotangent, for a positive first
moment. -/
theorem noise_le_coth {w Δ : ι → ℝ} {β χ m₁ S : ℝ} (hβ : 0 < β) (hw : ∀ i, 0 ≤ w i)
    (hpos : 0 < χ) (hm0 : 0 < m₁)
    (hχ : HasSum w (χ / 2)) (hm : HasSum (fun i ↦ w i * Δ i ^ 2) m₁)
    (hS : HasSum (fun i ↦ w i * noiseKernel β (Δ i)) S) :
    let ε := √(2 * m₁ / χ)
    S ≤ χ * ε / 2 * Real.coth (β * ε / 2) := by
  intro ε
  have hε : 0 < ε := Real.sqrt_pos.2 (by positivity)
  have h := (noise_bounds hβ hw hχ hm hS).2
  rw [noiseKernel_of_ne hε.ne'] at h
  refine h.trans_eq ?_
  ring

/-- Some gap carrying weight is at most the root mean square gap. -/
theorem exists_gap_le {w Δ : ι → ℝ} {W M : ℝ} (hw : ∀ i, 0 ≤ w i) (hpos : 0 < W)
    (hW : HasSum w W) (hM : HasSum (fun i ↦ w i * Δ i ^ 2) M) :
    ∃ i, 0 < w i ∧ |Δ i| ≤ √(M / W) := by
  by_contra! hcon
  have hbig (i : ι) (hi : 0 < w i) : M / W < Δ i ^ 2 := by
    rw [← sq_abs]
    exact (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt (hcon i hi))).1 (hcon i hi)
  have hz : HasSum (fun i ↦ w i * Δ i ^ 2 - w i * (M / W)) 0 := by
    have h := hM.sub (hW.mul_right (M / W))
    rwa [mul_div_cancel₀ _ hpos.ne', sub_self] at h
  have hnn (i : ι) : 0 ≤ w i * Δ i ^ 2 - w i * (M / W) := by
    rcases (hw i).eq_or_lt with h | h
    · simp [← h]
    · nlinarith [mul_pos h (sub_pos.2 (hbig i h))]
  have hall := (hasSum_zero_iff_of_nonneg hnn).1 hz
  have hw0 (i : ι) : w i = 0 := by
    by_contra hne
    have hi := (hw i).lt_of_ne' hne
    have h := congrFun hall i
    simp only [Pi.zero_apply] at h
    nlinarith [mul_pos hi (sub_pos.2 (hbig i hi))]
  obtain rfl : w = 0 := funext hw0
  exact hpos.ne' (hW.unique hasSum_zero)

/-! ## Temperature limits -/

private theorem tanh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 hx) (Real.cosh_pos x)

/-- The two noise bounds, solved for the inverse temperature. -/
theorem beta_window {β χ S ε : ℝ} (hβ : 0 < β) (hχ : 0 < χ) (hlow : χ / β ≤ S)
    (hup : S ≤ χ / 2 * noiseKernel β ε) :
    χ / S ≤ β ∧ (0 < ε → χ * ε / 2 < S → β ≤ 2 / ε * Real.artanh (χ * ε / (2 * S))) := by
  have hS : 0 < S := (div_pos hχ hβ).trans_le hlow
  refine ⟨(div_le_comm₀ hβ hS).1 hlow, fun hε hlt ↦ ?_⟩
  have hx : 0 < β * ε / 2 := by positivity
  have ht : 0 < Real.tanh (β * ε / 2) := tanh_pos hx
  rw [noiseKernel_of_ne hε.ne', Real.coth_eq_inv_tanh] at hup
  have h1 : Real.tanh (β * ε / 2) ≤ χ * ε / (2 * S) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hup ht.le
    have h2 : χ / 2 * (ε * (Real.tanh (β * ε / 2))⁻¹) * Real.tanh (β * ε / 2) = χ / 2 * ε := by
      rw [mul_assoc, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
    linarith
  have h2 : χ * ε / (2 * S) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have h3 := Real.artanh_le_artanh (Real.neg_one_lt_tanh _) h2 h1
  rw [Real.artanh_tanh] at h3
  calc
    β = 2 / ε * (β * ε / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- With `T = 1/(k_B β)`, the noise and static response cap the temperature. -/
theorem temperature_le {β χ S kB : ℝ} (hβ : 0 < β) (hχ : 0 < χ) (hk : 0 < kB)
    (hlow : χ / β ≤ S) : 1 / (kB * β) ≤ S / (kB * χ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := (div_le_iff₀ hβ).1 hlow
  nlinarith

/-- A family with one common gap attains the upper noise bound. -/
theorem noise_eq_of_single_gap {w : ι → ℝ} {β χ m₁ S Δ : ℝ} (hΔ : 0 ≤ Δ) (hpos : 0 < χ)
    (hχ : HasSum w (χ / 2)) (hm : HasSum (fun i ↦ w i * Δ ^ 2) m₁)
    (hS : HasSum (fun i ↦ w i * noiseKernel β Δ) S) :
    √(2 * m₁ / χ) = Δ ∧ S = χ / 2 * noiseKernel β √(2 * m₁ / χ) := by
  have h1 : √(2 * m₁ / χ) = Δ := by
    rw [hm.unique (hχ.mul_right _), show 2 * (χ / 2 * Δ ^ 2) / χ = Δ ^ 2 by field_simp,
      Real.sqrt_sq hΔ]
  exact ⟨h1, by rw [h1]; exact hS.unique (hχ.mul_right _)⟩

/-- One common positive gap also attains the upper limit on `β`. -/
theorem beta_eq_of_single_gap {β χ S Δ : ℝ} (hβ : 0 < β) (hχ : 0 < χ) (hΔ : 0 < Δ)
    (hS : S = χ / 2 * noiseKernel β Δ) :
    β = 2 / Δ * Real.artanh (χ * Δ / (2 * S)) := by
  have ht : 0 < Real.tanh (β * Δ / 2) := tanh_pos (by positivity)
  have h : χ * Δ / (2 * S) = Real.tanh (β * Δ / 2) := by
    rw [hS, noiseKernel_of_ne hΔ.ne', Real.coth_eq_inv_tanh]
    field_simp
  rw [h, Real.artanh_tanh]
  field_simp

/-- A family whose gaps all vanish attains the lower noise bound. -/
theorem noise_eq_of_zero_gaps {w : ι → ℝ} {β χ S : ℝ} (hχ : HasSum w (χ / 2))
    (hS : HasSum (fun i ↦ w i * noiseKernel β 0) S) : S = χ / β := by
  rw [noiseKernel_zero] at hS
  rw [hS.unique (hχ.mul_right _)]
  ring

/-! ## Ground state -/

/-- Zero-temperature sum rules for excitation strengths `W ≥ 0` at positive
excitation energies `Δ`. The noise `S = ∑ W` is the total strength and is
assumed positive, the first moment `m₁ = ∑ W Δ` is the energy-weighted strength,
and the static response `χ = 2 ∑ W/Δ` is twice the inverse-energy-weighted
strength. Three conclusions hold: some excitation with positive strength has
energy at most `√(2m₁/χ)`, this ceiling is at most `m₁/S`, and
`S ≤ χ √(2m₁/χ)/2`. -/
theorem ground_state_ceiling {W Δ : ι → ℝ} {χ m₁ S : ℝ} (hW : ∀ i, 0 ≤ W i)
    (hΔ : ∀ i, 0 < Δ i) (hS0 : 0 < S) (hS : HasSum W S)
    (hm : HasSum (fun i ↦ W i * Δ i) m₁) (hχ : HasSum (fun i ↦ W i / Δ i) (χ / 2)) :
    (∃ i, 0 < W i ∧ Δ i ≤ √(2 * m₁ / χ)) ∧ √(2 * m₁ / χ) ≤ m₁ / S ∧
      S ≤ χ * √(2 * m₁ / χ) / 2 := by
  have hw (i : ι) : 0 ≤ W i / Δ i := div_nonneg (hW i) (hΔ i).le
  have hχ0 : 0 < χ := by
    rcases (hχ.nonneg hw).eq_or_lt with h | h
    · have hz := (hasSum_zero_iff_of_nonneg hw).1 (h ▸ hχ)
      have hz' (i : ι) : W i = 0 := by
        have := congrFun hz i
        simpa [(hΔ i).ne'] using this
      obtain rfl : W = 0 := funext hz'
      exact absurd (hS.unique hasSum_zero) hS0.ne'
    · linarith
  have hm' : HasSum (fun i ↦ W i / Δ i * Δ i ^ 2) m₁ := by
    refine hm.congr_fun fun i ↦ ?_
    have := (hΔ i).ne'
    field_simp
  have hm0 : 0 ≤ m₁ := hm.nonneg fun i ↦ mul_nonneg (hW i) (hΔ i).le
  -- the square completed at the mean gap `S / (χ/2)`
  have hcs : S ^ 2 ≤ χ * m₁ / 2 := by
    let r := 2 * S / χ
    have h : HasSum (fun i ↦ W i * Δ i - 2 * r * W i + r ^ 2 * (W i / Δ i))
        (m₁ - 2 * r * S + r ^ 2 * (χ / 2)) :=
      (hm.sub (hS.mul_left (2 * r))).add (hχ.mul_left (r ^ 2))
    have h0 := h.nonneg fun i ↦ by
      have hi := hΔ i
      have : W i * Δ i - 2 * r * W i + r ^ 2 * (W i / Δ i) = W i / Δ i * (Δ i - r) ^ 2 := by
        field_simp
        ring
      rw [this]
      exact mul_nonneg (hw i) (sq_nonneg _)
    have h1 : m₁ - 2 * r * S + r ^ 2 * (χ / 2) = m₁ - 2 * S ^ 2 / χ := by
      simp only [r]
      field_simp
      ring
    rw [h1, sub_nonneg, div_le_iff₀ hχ0] at h0
    linarith
  have hε : √(2 * m₁ / χ) ^ 2 = 2 * m₁ / χ := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i, hi, hle⟩ := exists_gap_le hw (by positivity) hχ hm'
    refine ⟨i, ?_, ?_⟩
    · have := mul_pos hi (hΔ i)
      rwa [div_mul_cancel₀ _ (hΔ i).ne'] at this
    · rw [abs_of_pos (hΔ i)] at hle
      refine hle.trans_eq ?_
      congr 1
      field_simp
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, div_le_div_iff₀ hχ0 (by positivity)]
    nlinarith
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, mul_pow, hε]
    calc
      S ^ 2 ≤ χ * m₁ / 2 := hcs
      _ = _ := by field_simp

/-! ## Gibbs populations and matrix elements -/

open BECResponseTail

/-- Thermal mean of the diagonal matrix elements. -/
def thermalMean (E : ι → ℝ) (β : ℝ) (d : ι → ℝ) : ℝ := ∑' j, gibbsProbability E β j * d j

/-- Equal-time noise `⟨ρ²⟩ - ⟨ρ⟩²` from the squared matrix elements `I` and the
diagonal elements `d`. -/
def thermalNoise (E : ι → ℝ) (β : ℝ) (I : ι → ι → ℝ) (d : ι → ℝ) : ℝ :=
  (∑' i : ι × ι, gibbsProbability E β i.1 * I i.1 i.2) - thermalMean E β d ^ 2

/-- Response from ordered pairs with different energies. Both orders of a pair
occur and contribute equally. -/
def crossResponse (E : ι → ℝ) (β : ℝ) (I : ι → ι → ℝ) : ℝ :=
  ∑' i : ι × ι, if E i.1 = E i.2 then 0 else
    (gibbsProbability E β i.1 - gibbsProbability E β i.2) * I i.1 i.2 / (E i.2 - E i.1)

/-- The part of the noise carried by equal energies, including the diagonal. -/
def equalEnergyNoise (E : ι → ℝ) (β : ℝ) (I : ι → ι → ℝ) (d : ι → ℝ) : ℝ :=
  (∑' i : ι × ι, if E i.1 = E i.2 then gibbsProbability E β i.1 * I i.1 i.2 else 0) -
    thermalMean E β d ^ 2

/-- Static isothermal response `χ`, with its equal-energy term. -/
def staticResponse (E : ι → ℝ) (β : ℝ) (I : ι → ι → ℝ) (d : ι → ℝ) : ℝ :=
  crossResponse E β I + β * equalEnergyNoise E β I d

/-- The population difference times the energy difference. Its sum over
ordered pairs is `2 m₁`. -/
def pairedMoment (E : ι → ℝ) (β : ℝ) (I : ι → ι → ℝ) (i : ι × ι) : ℝ :=
  (gibbsProbability E β i.1 - gibbsProbability E β i.2) * ((E i.2 - E i.1) * I i.1 i.2)

private theorem gibbs_nonneg (E : ι → ℝ) (β : ℝ) (j : ι) : 0 ≤ gibbsProbability E β j :=
  div_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)

private theorem gibbs_ratio (E : ι → ℝ) (β : ℝ) (j k : ι) :
    gibbsProbability E β k = gibbsProbability E β j * Real.exp (-(β * (E k - E j))) := by
  unfold gibbsProbability boltzmann
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  congr 2
  ring

private theorem gibbs_coth (E : ι → ℝ) {β : ℝ} (hβ : 0 < β) {j k : ι} (h : E j ≠ E k) :
    (gibbsProbability E β j - gibbsProbability E β k) * Real.coth (β * (E k - E j) / 2) =
      gibbsProbability E β j + gibbsProbability E β k := by
  have hx : β * (E k - E j) / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hβ.ne' (sub_ne_zero.2 h.symm)) two_ne_zero
  rw [gibbs_ratio E β j k, show -(β * (E k - E j)) =
    -(β * (E k - E j) / 2) + -(β * (E k - E j) / 2) by ring]
  generalize β * (E k - E j) / 2 = x at hx
  have hs : Real.exp x - Real.exp (-x) ≠ 0 := by
    rw [sub_ne_zero]
    intro h'
    have := Real.exp_injective h'
    exact hx (by linarith)
  have he : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Real.coth_eq, Real.exp_add, mul_div_assoc', div_eq_iff hs]
  linear_combination (-2 * gibbsProbability E β j * Real.exp (-x)) * he

private theorem gibbs_quotient_nonneg (E : ι → ℝ) {β : ℝ} (hβ : 0 ≤ β) (j k : ι) :
    0 ≤ (gibbsProbability E β j - gibbsProbability E β k) / (E k - E j) := by
  rcases le_total (E j) (E k) with h | h
  · exact div_nonneg (sub_nonneg.2 (gibbs_probability_antitone E hβ h)) (sub_nonneg.2 h)
  · exact div_nonneg_of_nonpos (sub_nonpos.2 (gibbs_probability_antitone E hβ h))
      (sub_nonpos.2 h)

private theorem gibbs_strict {E : ι → ℝ} {β : ℝ} (hβ : 0 < β) (hZ : Summable (boltzmann E β))
    {j k : ι} (h : E j < E k) : gibbsProbability E β k < gibbsProbability E β j := by
  have hpos (i : ι) : 0 < boltzmann E β i := Real.exp_pos _
  refine div_lt_div_of_pos_right (Real.exp_lt_exp.2 ?_)
    (hZ.tsum_pos (fun i ↦ (hpos i).le) j (hpos j))
  nlinarith [mul_pos hβ (sub_pos.2 h)]

private theorem cross_nonneg (E : ι → ℝ) {β : ℝ} (hβ : 0 ≤ β) {I : ι → ι → ℝ}
    (hI : ∀ j k, 0 ≤ I j k) (i : ι × ι) :
    0 ≤ if E i.1 = E i.2 then 0 else
      (gibbsProbability E β i.1 - gibbsProbability E β i.2) * I i.1 i.2 / (E i.2 - E i.1) := by
  split_ifs
  · exact le_rfl
  · rw [mul_div_right_comm]
    exact mul_nonneg (gibbs_quotient_nonneg E hβ _ _) (hI _ _)

/-- The transition weights of a Gibbs state satisfy every hypothesis of the
abstract noise bounds. The diagonal elements enter through their deviation from
the mean, which keeps the equal-energy weights nonnegative. The last conclusion
is that the equal-energy part of the noise is nonnegative. -/
theorem gibbs_weights [Nonempty ι] {E : ι → ℝ} {β : ℝ} {I : ι → ι → ℝ} {d : ι → ℝ} {m₁ : ℝ}
    (hβ : 0 < β) (hZ : Summable (boltzmann E β)) (hI : ∀ j k, 0 ≤ I j k)
    (hsymm : ∀ j k, I j k = I k j) (hdiag : ∀ j, I j j = d j ^ 2)
    (hsum : Summable (fun i : ι × ι ↦ gibbsProbability E β i.1 * I i.1 i.2))
    (hm : HasSum (pairedMoment E β I) (2 * m₁)) :
    ∃ w : ι × ι → ℝ, (∀ i, 0 ≤ w i) ∧ HasSum w (staticResponse E β I d / 2) ∧
      HasSum (fun i ↦ w i * (E i.2 - E i.1) ^ 2) m₁ ∧
      HasSum (fun i ↦ w i * noiseKernel β (E i.2 - E i.1)) (thermalNoise E β I d) ∧
      HasSum (fun i : ι × ι ↦ if E i.1 = E i.2 then 0 else
        (gibbsProbability E β i.1 - gibbsProbability E β i.2) * I i.1 i.2 / (E i.2 - E i.1))
        (crossResponse E β I) ∧ 0 ≤ equalEnergyNoise E β I d := by
  classical
  let p := gibbsProbability E β
  let μ := thermalMean E β d
  have hp := gibbs_probability_sum E β hZ
  have hp0 : ∀ j, 0 ≤ p j := gibbs_nonneg E β
  have hinj : Function.Injective (fun j : ι ↦ (j, j)) := fun a b h ↦ congrArg Prod.fst h
  have hd2 : Summable (fun j ↦ p j * d j ^ 2) :=
    (hsum.comp_injective hinj).congr fun j ↦ by simp only [Function.comp, hdiag, p]
  have hd1 : Summable (fun j ↦ p j * d j) := by
    refine (hp.1.add hd2).of_norm_bounded fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 j)]
    have h : |d j| ≤ 1 + d j ^ 2 := by
      rw [← sq_abs]
      nlinarith [sq_nonneg (|d j| - 1), abs_nonneg (d j)]
    calc
      p j * |d j| ≤ p j * (1 + d j ^ 2) := mul_le_mul_of_nonneg_left h (hp0 j)
      _ = _ := by simp only [p]; ring
  have hmean : HasSum (fun j ↦ p j * d j) μ := hd1.hasSum
  -- centering changes the diagonal only, and by a total of `-μ²`
  let c (i : ι × ι) : ℝ := if i.1 = i.2 then p i.1 * ((d i.1 - μ) ^ 2 - d i.1 ^ 2) else 0
  have hc : HasSum c (-μ ^ 2) := by
    refine (hinj.hasSum_iff fun x hx ↦ ?_).1 ?_
    · exact ite_eq_right fun h ↦ hx ⟨x.1, Prod.ext rfl h⟩
    · have h := (hmean.mul_left (-2 * μ)).add ((hp.2 ▸ hp.1.hasSum).mul_left (μ ^ 2))
      rw [show -2 * μ * μ + μ ^ 2 * 1 = -μ ^ 2 by ring] at h
      refine h.congr_fun fun j ↦ ?_
      simp only [Function.comp, c, p, ite_true]
      ring
  let J (i : ι × ι) : ℝ := if i.1 = i.2 then (d i.1 - μ) ^ 2 else I i.1 i.2
  have hJ0 (i : ι × ι) : 0 ≤ J i := by
    simp only [J]
    split_ifs
    · exact sq_nonneg _
    · exact hI _ _
  have hJsymm (i : ι × ι) : J i.swap = J i := by
    rcases i with ⟨j, k⟩
    by_cases h : j = k
    · simp [h]
    · simp [J, h, Ne.symm h, hsymm k j]
  have hJne (i : ι × ι) (h : E i.1 ≠ E i.2) : J i = I i.1 i.2 :=
    ite_eq_right fun h' ↦ h (congrArg E h')
  have hpJ (i : ι × ι) : p i.1 * J i = p i.1 * I i.1 i.2 + c i := by
    rcases i with ⟨j, k⟩
    by_cases h : j = k
    · subst h
      simp only [J, c, ite_true, hdiag]
      ring
    · simp [J, c, h]
  have hS : HasSum (fun i ↦ p i.1 * J i) (thermalNoise E β I d) := by
    simp only [hpJ]
    exact hsum.hasSum.add hc
  have hSswap : HasSum (fun i : ι × ι ↦ p i.2 * J i) (thermalNoise E β I d) := by
    have h := (Equiv.prodComm ι ι).hasSum_iff.2 hS
    refine h.congr_fun fun i ↦ ?_
    simp only [Function.comp, Equiv.prodComm_apply, hJsymm, Prod.fst_swap]
  let w (i : ι × ι) : ℝ := if E i.1 = E i.2 then β / 2 * (p i.1 * J i) else
    (p i.1 - p i.2) / (E i.2 - E i.1) * J i / 2
  have hw0 (i : ι × ι) : 0 ≤ w i := by
    simp only [w]
    split_ifs
    · exact mul_nonneg (by positivity) (mul_nonneg (hp0 _) (hJ0 _))
    · exact div_nonneg (mul_nonneg (gibbs_quotient_nonneg E hβ.le _ _) (hJ0 _)) zero_le_two
  have hwk : HasSum (fun i ↦ w i * noiseKernel β (E i.2 - E i.1)) (thermalNoise E β I d) := by
    have h := (hS.add hSswap).div_const 2
    rw [add_self_div_two] at h
    refine h.congr_fun fun i ↦ ?_
    by_cases hE : E i.1 = E i.2
    · have hpp : p i.2 = p i.1 := by simp only [p, gibbsProbability, boltzmann, hE]
      simp only [w, ite_eq_left hE, hE, sub_self, noiseKernel_zero, hpp]
      field_simp
      ring
    · have hne : E i.2 - E i.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hE)
      simp only [w, ite_eq_right hE]
      have hg : (p i.1 - p i.2) * Real.coth (β * (E i.2 - E i.1) / 2) = p i.1 + p i.2 :=
        gibbs_coth E hβ hE
      rw [noiseKernel_of_ne hne, ← add_mul, ← hg]
      field_simp
  have hwsum : Summable w := by
    refine Summable.of_nonneg_of_le hw0 (fun i ↦ ?_) (hwk.summable.mul_right (β / 2))
    have h := mul_le_mul_of_nonneg_left (noiseKernel_ge hβ (E i.2 - E i.1)) (hw0 i)
    calc
      w i = w i * (2 / β) * (β / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  have hcross : HasSum (fun i : ι × ι ↦ if E i.1 = E i.2 then 0 else
      (p i.1 - p i.2) * I i.1 i.2 / (E i.2 - E i.1)) (crossResponse E β I) := by
    refine (Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) (hwsum.mul_left 2)).hasSum
    · split_ifs
      · exact le_rfl
      · rw [mul_div_right_comm]
        exact mul_nonneg (gibbs_quotient_nonneg E hβ.le _ _) (hI _ _)
    · split_ifs with hE
      · exact mul_nonneg zero_le_two (hw0 i)
      · simp only [w, ite_eq_right hE, hJne i hE]
        apply le_of_eq
        ring
  have heq : HasSum (fun i : ι × ι ↦ if E i.1 = E i.2 then p i.1 * J i else 0)
      (equalEnergyNoise E β I d) := by
    have hs : Summable (fun i : ι × ι ↦ if E i.1 = E i.2 then p i.1 * I i.1 i.2 else 0) := by
      refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) hsum
      · split_ifs
        · exact mul_nonneg (hp0 _) (hI _ _)
        · exact le_rfl
      · split_ifs
        · exact le_rfl
        · exact mul_nonneg (hp0 _) (hI _ _)
    refine (hs.hasSum.add hc).congr_fun fun i ↦ ?_
    by_cases hE : E i.1 = E i.2
    · simp only [ite_eq_left hE, hpJ]
    · have : i.1 ≠ i.2 := fun h ↦ hE (congrArg E h)
      simp only [ite_eq_right hE, c, ite_eq_right this, add_zero]
  have heq0 : 0 ≤ equalEnergyNoise E β I d := heq.nonneg fun i ↦ by
    split_ifs
    · exact mul_nonneg (hp0 _) (hJ0 _)
    · exact le_rfl
  refine ⟨w, hw0, ?_, ?_, hwk, hcross, heq0⟩
  · have h := (hcross.div_const 2).add (heq.mul_left (β / 2))
    rw [show crossResponse E β I / 2 + β / 2 * equalEnergyNoise E β I d =
      staticResponse E β I d / 2 by unfold staticResponse; ring] at h
    refine h.congr_fun fun i ↦ ?_
    by_cases hE : E i.1 = E i.2
    · simp only [w, ite_eq_left hE]
      ring
    · simp only [w, ite_eq_right hE, hJne i hE]
      ring
  · have h := hm.div_const 2
    rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at h
    refine h.congr_fun fun i ↦ ?_
    by_cases hE : E i.1 = E i.2
    · simp [pairedMoment, hE]
    · have hne : E i.2 - E i.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hE)
      simp only [w, ite_eq_right hE, hJne i hE, pairedMoment, p]
      field_simp

/-- Noise bounds for a Gibbs state with a finite or infinite set of levels.
All sums are over ordered pairs, `∑ (p_j - p_k)(E_k - E_j)I_jk = 2m₁`, and the
static response includes the equal-energy term. -/
theorem gibbs_noise_bounds [Nonempty ι] {E : ι → ℝ} {β : ℝ} {I : ι → ι → ℝ} {d : ι → ℝ} {m₁ : ℝ}
    (hβ : 0 < β) (hZ : Summable (boltzmann E β)) (hI : ∀ j k, 0 ≤ I j k)
    (hsymm : ∀ j k, I j k = I k j) (hdiag : ∀ j, I j j = d j ^ 2)
    (hsum : Summable (fun i : ι × ι ↦ gibbsProbability E β i.1 * I i.1 i.2))
    (hm : HasSum (pairedMoment E β I) (2 * m₁)) :
    let χ := staticResponse E β I d
    let S := thermalNoise E β I d
    0 ≤ χ ∧ χ / β ≤ S ∧ S ≤ χ / 2 * noiseKernel β √(2 * m₁ / χ) := by
  obtain ⟨w, hw, hχ, hm', hS, -⟩ := gibbs_weights hβ hZ hI hsymm hdiag hsum hm
  have := hχ.nonneg hw
  exact ⟨by linarith, noise_bounds hβ hw hχ hm' hS⟩

/-- Whenever the pairs of different energy respond, some transition driven by
the observable has a positive energy at most `√(2m₁/χ')`, with `χ'` the
response of those pairs alone. -/
theorem gibbs_exists_transition [Nonempty ι] {E : ι → ℝ} {β : ℝ} {I : ι → ι → ℝ} {d : ι → ℝ}
    {m₁ : ℝ} (hβ : 0 < β) (hZ : Summable (boltzmann E β)) (hI : ∀ j k, 0 ≤ I j k)
    (hsymm : ∀ j k, I j k = I k j) (hdiag : ∀ j, I j j = d j ^ 2)
    (hsum : Summable (fun i : ι × ι ↦ gibbsProbability E β i.1 * I i.1 i.2))
    (hm : HasSum (pairedMoment E β I) (2 * m₁)) (hpos : 0 < crossResponse E β I) :
    ∃ j k, E j < E k ∧ 0 < I j k ∧ E k - E j ≤ √(2 * m₁ / crossResponse E β I) := by
  obtain ⟨-, -, -, -, -, hc, -⟩ := gibbs_weights hβ hZ hI hsymm hdiag hsum hm
  have hmom : HasSum (fun i : ι × ι ↦ (if E i.1 = E i.2 then 0 else
      (gibbsProbability E β i.1 - gibbsProbability E β i.2) * I i.1 i.2 /
        (E i.2 - E i.1)) * (E i.2 - E i.1) ^ 2) (2 * m₁) := by
    refine hm.congr_fun fun i ↦ ?_
    by_cases hE : E i.1 = E i.2
    · simp [pairedMoment, hE]
    · have hne : E i.2 - E i.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hE)
      simp only [ite_eq_right hE, pairedMoment]
      field_simp
  obtain ⟨⟨j, k⟩, hw, hle⟩ := exists_gap_le (cross_nonneg E hβ.le hI) hpos hc hmom
  have hE : E j ≠ E k := fun h ↦ by simp [h] at hw
  have hIpos : 0 < I j k := (hI j k).lt_of_ne' fun h ↦ by simp [h] at hw
  rcases hE.lt_or_gt with h | h
  · exact ⟨j, k, h, hIpos, (le_abs_self _).trans hle⟩
  · refine ⟨k, j, h, hsymm j k ▸ hIpos, (le_abs_self _).trans ?_⟩
    rwa [abs_sub_comm]

/-- The response of the unequal-energy pairs is positive exactly when the
observable connects two levels of different energy. -/
theorem crossResponse_pos_iff [Nonempty ι] {E : ι → ℝ} {β : ℝ} {I : ι → ι → ℝ} {d : ι → ℝ}
    {m₁ : ℝ} (hβ : 0 < β) (hZ : Summable (boltzmann E β)) (hI : ∀ j k, 0 ≤ I j k)
    (hsymm : ∀ j k, I j k = I k j) (hdiag : ∀ j, I j j = d j ^ 2)
    (hsum : Summable (fun i : ι × ι ↦ gibbsProbability E β i.1 * I i.1 i.2))
    (hm : HasSum (pairedMoment E β I) (2 * m₁)) :
    0 < crossResponse E β I ↔ ∃ j k, E j < E k ∧ 0 < I j k := by
  constructor
  · intro h
    obtain ⟨j, k, h1, h2, -⟩ := gibbs_exists_transition hβ hZ hI hsymm hdiag hsum hm h
    exact ⟨j, k, h1, h2⟩
  · rintro ⟨j, k, h1, h2⟩
    obtain ⟨-, -, -, -, -, hc, -⟩ := gibbs_weights hβ hZ hI hsymm hdiag hsum hm
    refine hc.summable.tsum_pos (cross_nonneg E hβ.le hI) (j, k) ?_
    simp only [ite_eq_right h1.ne]
    exact div_pos (mul_pos (sub_pos.2 (gibbs_strict hβ hZ h1)) h2) (sub_pos.2 h1)

/-- The equal-energy term only adds to the static response. -/
theorem crossResponse_le_staticResponse [Nonempty ι] {E : ι → ℝ} {β : ℝ} {I : ι → ι → ℝ}
    {d : ι → ℝ} {m₁ : ℝ} (hβ : 0 < β) (hZ : Summable (boltzmann E β)) (hI : ∀ j k, 0 ≤ I j k)
    (hsymm : ∀ j k, I j k = I k j) (hdiag : ∀ j, I j j = d j ^ 2)
    (hsum : Summable (fun i : ι × ι ↦ gibbsProbability E β i.1 * I i.1 i.2))
    (hm : HasSum (pairedMoment E β I) (2 * m₁)) :
    crossResponse E β I ≤ staticResponse E β I d := by
  obtain ⟨-, -, -, -, -, -, h⟩ := gibbs_weights hβ hZ hI hsymm hdiag hsum hm
  exact le_add_of_nonneg_right (mul_nonneg hβ.le h)

/-- The upward-pair moment used for the density response has the same total as
the sum over ordered pairs. -/
theorem pairedMoment_hasSum {E : ι → ℝ} {β : ℝ} {I : ι → ι → ℝ} {M : ℝ}
    (hsymm : ∀ j k, I j k = I k j)
    (h : HasSum (fun i ↦ firstMoment (upwardGap E i)
      (upwardWeight E (gibbsProbability E β) I i)) M) :
    HasSum (pairedMoment E β I) M := by
  have h2 := (h.add ((Equiv.prodComm ι ι).hasSum_iff.2 h)).div_const 2
  rw [add_self_div_two] at h2
  refine h2.congr_fun fun i ↦ ?_
  rcases i with ⟨j, k⟩
  rcases lt_trichotomy (E j) (E k) with hlt | heq | hgt
  · have hn : ¬ E k < E j := hlt.asymm
    simp only [Function.comp, Equiv.prodComm_apply, Prod.swap, firstMoment, upwardGap,
      upwardWeight, pairedMoment, hlt, hn, ite_true, ite_false, mul_zero,
      max_eq_right (sub_nonneg.mpr hlt.le), add_zero]
    ring
  · simp [firstMoment, upwardWeight, pairedMoment, heq]
  · simp only [Function.comp, Equiv.prodComm_apply, Prod.swap, firstMoment, upwardGap,
      upwardWeight, pairedMoment, ite_eq_left hgt, ite_eq_right hgt.asymm, mul_zero,
      max_eq_right (sub_nonneg.mpr hgt.le), hsymm k j, zero_add]
    ring

/-! ## Finite matrices -/

section Matrices

open Matrix QuantumNetwork

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix elements of an observable in an energy eigenbasis of `H`. -/
def eigenElements {H : Matrix n n ℂ} (hH : H.IsHermitian) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  star (hH.eigenvectorUnitary : Matrix n n ℂ) * ρ * (hH.eigenvectorUnitary : Matrix n n ℂ)

/-- Squared matrix elements between energy eigenvectors. -/
def levelIntensity {H : Matrix n n ℂ} (hH : H.IsHermitian) (ρ : Matrix n n ℂ) (j k : n) : ℝ :=
  ‖eigenElements hH ρ j k‖ ^ 2

/-- Diagonal matrix elements in the energy eigenbasis. -/
def levelDiagonal {H : Matrix n n ℂ} (hH : H.IsHermitian) (ρ : Matrix n n ℂ) (j : n) : ℝ :=
  (eigenElements hH ρ j j).re

/-- `⟨ρ²⟩ - ⟨ρ⟩²` in the Gibbs state `exp(-βH)/Z`, written with traces. -/
def gibbsVariance (H : Matrix n n ℂ) (β : ℝ) (ρ : Matrix n n ℂ) : ℝ :=
  (FiniteGibbsClock.gibbs H β * (ρ * ρ)).trace.re -
    (FiniteGibbsClock.gibbs H β * ρ).trace.re ^ 2

/-- First energy moment `m₁ = ½⟨[ρ, [H, ρ]]⟩` in the Gibbs state. -/
def gibbsEnergyMoment (H : Matrix n n ℂ) (β : ℝ) (ρ : Matrix n n ℂ) : ℝ :=
  (FiniteGibbsClock.gibbs H β *
    (ρ * (H * ρ - ρ * H) - (H * ρ - ρ * H) * ρ)).trace.re / 2

/-- Static response of the Gibbs state from the energies and matrix elements,
with the equal-energy term. -/
def gibbsStaticResponse {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) (ρ : Matrix n n ℂ) : ℝ :=
  staticResponse hH.eigenvalues β (levelIntensity hH ρ) (levelDiagonal hH ρ)

private theorem unitary_mul_star {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix n n ℂ) * star (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
  Unitary.coe_mul_star_self _

private theorem eigenElements_mul {H : Matrix n n ℂ} (hH : H.IsHermitian) (X Y : Matrix n n ℂ) :
    eigenElements hH (X * Y) = eigenElements hH X * eigenElements hH Y := by
  unfold eigenElements
  calc
    _ = star (hH.eigenvectorUnitary : Matrix n n ℂ) * X * 1 * Y *
        (hH.eigenvectorUnitary : Matrix n n ℂ) := by simp only [mul_one, mul_assoc]
    _ = _ := by
      rw [← unitary_mul_star hH]
      simp only [mul_assoc]

private theorem eigenElements_sub {H : Matrix n n ℂ} (hH : H.IsHermitian) (X Y : Matrix n n ℂ) :
    eigenElements hH (X - Y) = eigenElements hH X - eigenElements hH Y := by
  simp only [eigenElements, mul_sub, sub_mul]

private theorem eigenElements_self {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    eigenElements hH H = diagonal (fun j ↦ (hH.eigenvalues j : ℂ)) := by
  have h := hH.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h
  exact h

private theorem eigenElements_star {H ρ : Matrix n n ℂ} (hH : H.IsHermitian)
    (hρ : ρ.IsHermitian) (j k : n) :
    eigenElements hH ρ k j = star (eigenElements hH ρ j k) := by
  have h : (eigenElements hH ρ).IsHermitian := by
    unfold eigenElements
    exact Matrix.isHermitian_conjTranspose_mul_mul _ hρ
  exact (h.apply k j).symm

private theorem gibbs_spectral {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    FiniteGibbsClock.gibbs H β = (hH.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun j ↦ (gibbsProbability hH.eigenvalues β j : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
  let u : (Matrix n n ℂ)ˣ := Unitary.toUnits hH.eigenvectorUnitary
  have hH' : H = (u : Matrix n n ℂ) * diagonal (fun j ↦ (hH.eigenvalues j : ℂ)) *
      ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hb : FiniteGibbsClock.boltzmann H β = (hH.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun j ↦ (boltzmann hH.eigenvalues β j : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
    have h1 : (-β) • H = (u : Matrix n n ℂ) *
        diagonal (fun j ↦ ((-β * hH.eigenvalues j : ℝ) : ℂ)) *
          ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
      conv_lhs => rw [hH']
      rw [← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]
      congr 3
      funext j
      simp [Complex.real_smul]
    rw [FiniteGibbsClock.boltzmann, h1, Matrix.exp_units_conj, Matrix.exp_diagonal]
    have h2 : NormedSpace.exp (fun j ↦ ((-β * hH.eigenvalues j : ℝ) : ℂ)) =
        fun j ↦ (boltzmann hH.eigenvalues β j : ℂ) := by
      funext j
      rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, boltzmann, Complex.ofReal_exp]
    rw [h2]
    rfl
  have hZ : FiniteGibbsClock.partition H β = ∑' j, boltzmann hH.eigenvalues β j := by
    rw [FiniteGibbsClock.partition, hb, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
      Matrix.trace_diagonal, tsum_fintype, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [FiniteGibbsClock.gibbs, hb, hZ, ← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]
  congr 3
  funext j
  simp [gibbsProbability, Complex.real_smul, div_eq_inv_mul]

private theorem gibbs_trace {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) (X : Matrix n n ℂ) :
    (FiniteGibbsClock.gibbs H β * X).trace.re =
      ∑ j, gibbsProbability hH.eigenvalues β j * (eigenElements hH X j j).re := by
  rw [gibbs_spectral hH, mul_assoc, mul_assoc, Matrix.trace_mul_comm, mul_assoc]
  change (diagonal _ * eigenElements hH X).trace.re = _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum,
    Complex.re_ofReal_mul]

private theorem levelIntensity_eq {H ρ : Matrix n n ℂ} (hH : H.IsHermitian)
    (hρ : ρ.IsHermitian) (j k : n) :
    eigenElements hH ρ j k * eigenElements hH ρ k j = (levelIntensity hH ρ j k : ℂ) := by
  rw [eigenElements_star hH hρ j k, levelIntensity]
  exact_mod_cast Complex.mul_conj' (eigenElements hH ρ j k)

private theorem levelIntensity_symm {H ρ : Matrix n n ℂ} (hH : H.IsHermitian)
    (hρ : ρ.IsHermitian) (j k : n) : levelIntensity hH ρ j k = levelIntensity hH ρ k j := by
  rw [levelIntensity, levelIntensity, eigenElements_star hH hρ j k, norm_star]

private theorem levelIntensity_diag {H ρ : Matrix n n ℂ} (hH : H.IsHermitian)
    (hρ : ρ.IsHermitian) (j : n) : levelIntensity hH ρ j j = levelDiagonal hH ρ j ^ 2 := by
  have h := eigenElements_star hH hρ j j
  have him : (eigenElements hH ρ j j).im = 0 := by
    have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  rw [levelIntensity, levelDiagonal, Complex.sq_norm, Complex.normSq_apply, him]
  ring

private theorem eigenElements_sq_diag {H ρ : Matrix n n ℂ} (hH : H.IsHermitian)
    (hρ : ρ.IsHermitian) (j : n) :
    (eigenElements hH (ρ * ρ) j j).re = ∑ k, levelIntensity hH ρ j k := by
  rw [eigenElements_mul, Matrix.mul_apply]
  simp only [levelIntensity_eq hH hρ, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- The trace form of the noise is the sum over matrix elements. -/
theorem gibbsVariance_eq {H ρ : Matrix n n ℂ} (hH : H.IsHermitian) (hρ : ρ.IsHermitian) (β : ℝ) :
    gibbsVariance H β ρ =
      thermalNoise hH.eigenvalues β (levelIntensity hH ρ) (levelDiagonal hH ρ) := by
  rw [gibbsVariance, gibbs_trace hH, gibbs_trace hH, thermalNoise, thermalMean, tsum_fintype,
    tsum_fintype, Fintype.sum_prod_type]
  simp only [eigenElements_sq_diag hH hρ, Finset.mul_sum, levelDiagonal]

/-- The double commutator gives half the sum over ordered pairs. -/
theorem gibbsEnergyMoment_hasSum {H ρ : Matrix n n ℂ} (hH : H.IsHermitian)
    (hρ : ρ.IsHermitian) (β : ℝ) :
    HasSum (pairedMoment hH.eigenvalues β (levelIntensity hH ρ))
      (2 * gibbsEnergyMoment H β ρ) := by
  let E := hH.eigenvalues
  let p := gibbsProbability E β
  let I := levelIntensity hH ρ
  have hdiag (j : n) :
      (eigenElements hH (ρ * (H * ρ - ρ * H) - (H * ρ - ρ * H) * ρ) j j).re =
        ∑ k, 2 * ((E k - E j) * I j k) := by
    rw [eigenElements_sub, eigenElements_mul, eigenElements_mul, eigenElements_sub,
      eigenElements_mul, eigenElements_mul, eigenElements_self, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    have hk (k : n) : (eigenElements hH ρ j k *
        (diagonal (fun j ↦ (E j : ℂ)) * eigenElements hH ρ -
          eigenElements hH ρ * diagonal (fun j ↦ (E j : ℂ))) k j -
        (diagonal (fun j ↦ (E j : ℂ)) * eigenElements hH ρ -
          eigenElements hH ρ * diagonal (fun j ↦ (E j : ℂ))) j k * eigenElements hH ρ k j) =
        ((2 * ((E k - E j) * I j k) : ℝ) : ℂ) := by
      simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      push_cast
      rw [show ((I j k : ℝ) : ℂ) = _ from (levelIntensity_eq hH hρ j k).symm]
      ring
    rw [Finset.sum_congr rfl fun k _ ↦ hk k, ← Complex.ofReal_sum, Complex.ofReal_re]
  have h1 : 2 * gibbsEnergyMoment H β ρ = 2 * ∑ j, ∑ k, p j * ((E k - E j) * I j k) := by
    rw [gibbsEnergyMoment, gibbs_trace hH, mul_div_cancel₀ _ (two_ne_zero' ℝ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdiag, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [p, E]
    ring
  have h2 : ∑ j, ∑ k, p k * ((E k - E j) * I j k) =
      -∑ j, ∑ k, p j * ((E k - E j) * I j k) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [I, levelIntensity_symm hH hρ k j]
    ring
  have h3 : ∑ i : n × n, pairedMoment E β I i = 2 * gibbsEnergyMoment H β ρ := by
    rw [h1, Fintype.sum_prod_type]
    simp only [pairedMoment, sub_mul, Finset.sum_sub_distrib]
    simp only [sub_mul, p] at h2 ⊢
    linarith
  exact h3 ▸ hasSum_fintype _

/-- Two-sided noise bound for the Gibbs state of an actual finite Hermitian
matrix `H` and a Hermitian observable. The noise and the first moment are
traces; no hypothesis on the levels is made. -/
theorem finite_gibbs_noise_bounds [Nonempty n] {H ρ : Matrix n n ℂ} (hH : H.IsHermitian)
    (hρ : ρ.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    let χ := gibbsStaticResponse hH β ρ
    let S := gibbsVariance H β ρ
    0 ≤ χ ∧ χ / β ≤ S ∧ S ≤ χ / 2 * noiseKernel β √(2 * gibbsEnergyMoment H β ρ / χ) := by
  have h := gibbs_noise_bounds (I := levelIntensity hH ρ) hβ Summable.of_finite
    (fun _ _ ↦ sq_nonneg _) (levelIntensity_symm hH hρ) (levelIntensity_diag hH hρ)
    Summable.of_finite (gibbsEnergyMoment_hasSum hH hρ β)
  rw [← gibbsVariance_eq hH hρ] at h
  exact h

private theorem commutator_element {H : Matrix n n ℂ} (hH : H.IsHermitian) (ρ : Matrix n n ℂ)
    (j k : n) : eigenElements hH (H * ρ - ρ * H) j k =
      ((hH.eigenvalues j - hH.eigenvalues k : ℝ) : ℂ) * eigenElements hH ρ j k := by
  rw [eigenElements_sub, eigenElements_mul, eigenElements_mul, eigenElements_self,
    Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  push_cast
  ring

private theorem eigenElements_eq_zero {H X : Matrix n n ℂ} (hH : H.IsHermitian)
    (h : eigenElements hH X = 0) : X = 0 := by
  have hU := unitary_mul_star hH
  calc
    X = ((hH.eigenvectorUnitary : Matrix n n ℂ) * star (hH.eigenvectorUnitary : Matrix n n ℂ)) *
        X * ((hH.eigenvectorUnitary : Matrix n n ℂ) *
          star (hH.eigenvectorUnitary : Matrix n n ℂ)) := by rw [hU, one_mul, mul_one]
    _ = (hH.eigenvectorUnitary : Matrix n n ℂ) * eigenElements hH X *
        star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
      simp only [eigenElements, mul_assoc]
    _ = 0 := by rw [h, mul_zero, zero_mul]

/-- The unequal-energy response of a finite Gibbs state is positive exactly when
the observable does not commute with the Hamiltonian. -/
theorem finite_crossResponse_pos_iff [Nonempty n] {H ρ : Matrix n n ℂ} (hH : H.IsHermitian)
    (hρ : ρ.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    0 < crossResponse hH.eigenvalues β (levelIntensity hH ρ) ↔ H * ρ ≠ ρ * H := by
  rw [crossResponse_pos_iff (I := levelIntensity hH ρ) hβ Summable.of_finite (fun _ _ ↦ sq_nonneg _)
    (levelIntensity_symm hH hρ) (levelIntensity_diag hH hρ) Summable.of_finite
    (gibbsEnergyMoment_hasSum hH hρ β)]
  constructor
  · rintro ⟨j, k, h1, h2⟩ h
    have h3 := commutator_element hH ρ j k
    rw [h, sub_self, eigenElements, mul_zero, zero_mul, Matrix.zero_apply, eq_comm,
      mul_eq_zero, Complex.ofReal_eq_zero, sub_eq_zero] at h3
    rcases h3 with h3 | h3
    · exact h1.ne h3
    · simp [levelIntensity, h3] at h2
  · intro h
    by_contra! hcon
    refine h (sub_eq_zero.1 (eigenElements_eq_zero hH ?_))
    have hz {j k : n} (hlt : hH.eigenvalues j < hH.eigenvalues k) : levelIntensity hH ρ j k = 0 :=
      (hcon j k hlt).antisymm (sq_nonneg _)
    ext j k
    rw [commutator_element, Matrix.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero, sub_eq_zero]
    rcases lt_trichotomy (hH.eigenvalues j) (hH.eigenvalues k) with hlt | heq | hgt
    · exact Or.inr (norm_eq_zero.1 (sq_eq_zero_iff.1 (hz hlt)))
    · exact Or.inl heq
    · exact Or.inr (norm_eq_zero.1 (sq_eq_zero_iff.1
        ((levelIntensity_symm hH hρ j k).trans (hz hgt))))

/-- The static response of a finite Gibbs state is positive exactly when the
noise is. -/
theorem finite_gibbs_response_pos_iff [Nonempty n] {H ρ : Matrix n n ℂ} (hH : H.IsHermitian)
    (hρ : ρ.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    0 < gibbsStaticResponse hH β ρ ↔ 0 < gibbsVariance H β ρ := by
  obtain ⟨h0, hlow, hup⟩ := finite_gibbs_noise_bounds hH hρ hβ
  refine ⟨fun h ↦ (div_pos h hβ).trans_le hlow, fun h ↦ h0.lt_of_ne fun hz ↦ ?_⟩
  rw [← hz, zero_div, zero_mul] at hup
  exact absurd h hup.not_gt

/-- An observable that does not commute with the Hamiltonian has a positive
static response. -/
theorem finite_gibbs_response_pos [Nonempty n] {H ρ : Matrix n n ℂ} (hH : H.IsHermitian)
    (hρ : ρ.IsHermitian) {β : ℝ} (hβ : 0 < β) (hne : H * ρ ≠ ρ * H) :
    0 < gibbsStaticResponse hH β ρ :=
  ((finite_crossResponse_pos_iff hH hρ hβ).2 hne).trans_le
    (crossResponse_le_staticResponse hβ Summable.of_finite (fun _ _ ↦ sq_nonneg _)
      (levelIntensity_symm hH hρ) (levelIntensity_diag hH hρ) Summable.of_finite
      (gibbsEnergyMoment_hasSum hH hρ β))

/-- Inverse-temperature window for the same finite Gibbs state. The response is
positive exactly when the noise is (`finite_gibbs_response_pos_iff`), and in
particular when the observable does not commute with `H`
(`finite_gibbs_response_pos`). -/
theorem finite_gibbs_beta_window [Nonempty n] {H ρ : Matrix n n ℂ} (hH : H.IsHermitian)
    (hρ : ρ.IsHermitian) {β : ℝ} (hβ : 0 < β) (hχ : 0 < gibbsStaticResponse hH β ρ) :
    let χ := gibbsStaticResponse hH β ρ
    let S := gibbsVariance H β ρ
    let ε := √(2 * gibbsEnergyMoment H β ρ / χ)
    χ / S ≤ β ∧ (0 < ε → χ * ε / 2 < S → β ≤ 2 / ε * Real.artanh (χ * ε / (2 * S))) :=
  beta_window hβ hχ (finite_gibbs_noise_bounds hH hρ hβ).2.1
    (finite_gibbs_noise_bounds hH hρ hβ).2.2

/-- If the observable does not commute with the Hamiltonian, some transition of
the finite Gibbs state driven by it has a positive energy at most `√(2m₁/χ')`,
with `χ'` the response of the pairs with different energy, which is then
positive (`finite_crossResponse_pos_iff`). -/
theorem finite_gibbs_exists_transition [Nonempty n] {H ρ : Matrix n n ℂ} (hH : H.IsHermitian)
    (hρ : ρ.IsHermitian) {β : ℝ} (hβ : 0 < β) (hne : H * ρ ≠ ρ * H) :
    ∃ j k, hH.eigenvalues j < hH.eigenvalues k ∧ eigenElements hH ρ j k ≠ 0 ∧
      hH.eigenvalues k - hH.eigenvalues j ≤ √(2 * gibbsEnergyMoment H β ρ /
        crossResponse hH.eigenvalues β (levelIntensity hH ρ)) := by
  obtain ⟨j, k, h1, h2, h3⟩ := gibbs_exists_transition
    (I := levelIntensity hH ρ) hβ Summable.of_finite
    (fun _ _ ↦ sq_nonneg _) (levelIntensity_symm hH hρ) (levelIntensity_diag hH hρ)
    Summable.of_finite (gibbsEnergyMoment_hasSum hH hρ β)
    ((finite_crossResponse_pos_iff hH hρ hβ).2 hne)
  exact ⟨j, k, h1, fun h ↦ by simp [levelIntensity, h] at h2, h3⟩

/-- Ground-state sum rules for a finite Hermitian matrix with a nondegenerate
lowest level `g`. The noise `S = ⟨ρ²⟩ - ⟨ρ⟩²` in that eigenvector is assumed
positive. The first moment `m₁` sums the squared matrix elements from `g` to the
other levels, each weighted by its excitation energy, and the static response
`χ` is twice the sum with the inverse excitation energy as weight. Three
conclusions hold: some excited level reached by the observable lies within
`√(2m₁/χ)` of the ground state, this ceiling is at most `m₁/S`, and
`S ≤ χ √(2m₁/χ)/2`. -/
theorem finite_ground_state_ceiling {H ρ : Matrix n n ℂ} (hH : H.IsHermitian)
    (hρ : ρ.IsHermitian) {g : n} (hg : ∀ i, i ≠ g → hH.eigenvalues g < hH.eigenvalues i)
    (hS : 0 < (eigenElements hH (ρ * ρ) g g).re - levelDiagonal hH ρ g ^ 2) :
    let S := (eigenElements hH (ρ * ρ) g g).re - levelDiagonal hH ρ g ^ 2
    let gap := fun i : {i // i ≠ g} ↦ hH.eigenvalues i - hH.eigenvalues g
    let m₁ := ∑ i : {i // i ≠ g}, levelIntensity hH ρ g i * gap i
    let χ := 2 * ∑ i : {i // i ≠ g}, levelIntensity hH ρ g i / gap i
    (∃ i, i ≠ g ∧ eigenElements hH ρ g i ≠ 0 ∧
      hH.eigenvalues i - hH.eigenvalues g ≤ √(2 * m₁ / χ)) ∧
      √(2 * m₁ / χ) ≤ m₁ / S ∧ S ≤ χ * √(2 * m₁ / χ) / 2 := by
  intro S gap m₁ χ
  have hSsum : ∑ i : {i // i ≠ g}, levelIntensity hH ρ g i = S := by
    simp only [S]
    rw [eigenElements_sq_diag hH hρ, ← levelIntensity_diag hH hρ,
      ← Finset.sum_erase_eq_sub (Finset.mem_univ g)]
    exact (Finset.sum_subtype _ (fun x ↦ by simp) _).symm
  have h := ground_state_ceiling (W := fun i : {i // i ≠ g} ↦ levelIntensity hH ρ g i)
    (Δ := gap) (χ := χ) (m₁ := m₁) (S := S) (fun _ ↦ sq_nonneg _)
    (fun i ↦ sub_pos.2 (hg i i.2)) hS (hSsum ▸ hasSum_fintype _) (hasSum_fintype _)
    (by
      rw [show χ / 2 = ∑ i : {i // i ≠ g}, levelIntensity hH ρ g i / gap i by
        simp only [χ]; ring]
      exact hasSum_fintype _)
  obtain ⟨⟨i, hi, hle⟩, h2⟩ := h
  exact ⟨⟨i, i.2, fun h0 ↦ by simp [levelIntensity, h0] at hi, hle⟩, h2⟩

/-- A concrete case of `finite_gibbs_beta_window`, `finite_gibbs_exists_transition` and
`finite_ground_state_ceiling`: levels `0` and
`Δ > 0` with the observable `σ_x`, at any positive `β`. The observable does not
commute with `H`, the response `χ` is positive, the noise is one, the root mean
square gap `√(2m₁/χ)` equals `Δ`, and `χΔ/2` lies below the noise, so both sides
of `finite_gibbs_beta_window` apply. The lowest level is nondegenerate and its
noise is positive, as `finite_ground_state_ceiling` asks. -/
theorem twoLevel_example {Δ β : ℝ} (hΔ : 0 < Δ) (hβ : 0 < β) :
    let H := FiniteGibbsClock.twoLevel Δ
    let hH := FiniteGibbsClock.twoLevel_hermitian Δ
    let χ := gibbsStaticResponse hH β pauliX
    H * pauliX ≠ pauliX * H ∧ 0 < χ ∧ gibbsVariance H β pauliX = 1 ∧
      √(2 * gibbsEnergyMoment H β pauliX / χ) = Δ ∧ χ * Δ / 2 < gibbsVariance H β pauliX ∧
      ∃ g, (∀ i, i ≠ g → hH.eigenvalues g < hH.eigenvalues i) ∧
        0 < (eigenElements hH (pauliX * pauliX) g g).re - levelDiagonal hH pauliX g ^ 2 := by
  intro H hH χ
  have hX : pauliX.IsHermitian := pauliX_conjTranspose
  have hne : H * pauliX ≠ pauliX * H := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [H, FiniteGibbsClock.twoLevel, pauliX, Matrix.mul_apply, Fin.sum_univ_two] at h01
    exact hΔ.ne (by exact_mod_cast h01)
  have hχ : 0 < χ := finite_gibbs_response_pos hH hX hβ hne
  let E := hH.eigenvalues
  have hsum : E 0 + E 1 = Δ := by
    have h := hH.trace_eq_sum_eigenvalues
    simp only [FiniteGibbsClock.twoLevel, Matrix.trace_diagonal, Fin.sum_univ_two] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add] at h
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_add]
    exact h.symm
  have hprod : E 0 * E 1 = 0 := by
    have h := hH.det_eq_prod_eigenvalues
    simp only [FiniteGibbsClock.twoLevel, Matrix.det_diagonal, Fin.prod_univ_two] at h
    simp only [Matrix.cons_val_zero, zero_mul] at h
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_mul, Complex.ofReal_zero]
    exact h.symm
  have hδ : (E 1 - E 0) ^ 2 = Δ ^ 2 := by rw [← hsum]; linear_combination (-4) * hprod
  have hE : E 0 ≠ E 1 := fun h ↦ by
    rw [h, sub_self] at hδ
    nlinarith
  have hanti : H * pauliX + pauliX * H = (Δ : ℂ) • pauliX := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, FiniteGibbsClock.twoLevel, pauliX, Matrix.vecMul_diagonal]
  have hx (j : Fin 2) : eigenElements hH pauliX j j = 0 := by
    have h1 : eigenElements hH (H * pauliX + pauliX * H) =
        eigenElements hH (H * pauliX) + eigenElements hH (pauliX * H) := by
      simp only [eigenElements, mul_add, add_mul]
    have h2 : eigenElements hH ((Δ : ℂ) • pauliX) = (Δ : ℂ) • eigenElements hH pauliX := by
      simp only [eigenElements, mul_smul_comm, smul_mul_assoc]
    rw [hanti, h2, eigenElements_mul, eigenElements_mul, eigenElements_self] at h1
    have h3 := congrFun (congrFun h1 j) j
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      smul_eq_mul] at h3
    have h4 : ((Δ - 2 * E j : ℝ) : ℂ) * eigenElements hH pauliX j j = 0 := by
      push_cast
      linear_combination h3
    refine (mul_eq_zero.1 h4).resolve_left ?_
    rw [Complex.ofReal_eq_zero, ← hsum]
    fin_cases j <;> intro h5 <;> simp only [Fin.zero_eta, Fin.mk_one] at h5 <;>
      exact hE (by linarith)
  have hone (j : Fin 2) : (eigenElements hH (pauliX * pauliX) j j).re = 1 := by
    have h : eigenElements hH (pauliX * pauliX) = 1 := by
      rw [pauliX_mul_self, eigenElements, mul_one, Unitary.coe_star_mul_self]
    rw [h, Matrix.one_apply_eq, Complex.one_re]
  have hd (j : Fin 2) : levelDiagonal hH pauliX j = 0 := by rw [levelDiagonal, hx, Complex.zero_re]
  have hI0 (j : Fin 2) : levelIntensity hH pauliX j j = 0 := by
    rw [levelIntensity_diag hH hX, hd]
    norm_num
  have hI01 : levelIntensity hH pauliX 0 1 = 1 := by
    have h := eigenElements_sq_diag hH hX 0
    rw [hone, Fin.sum_univ_two, hI0, zero_add] at h
    exact h.symm
  have hI10 : levelIntensity hH pauliX 1 0 = 1 := (levelIntensity_symm hH hX 1 0).trans hI01
  let p := gibbsProbability E β
  have hp : p 0 + p 1 = 1 := by
    have := (gibbs_probability_sum E β Summable.of_finite).2
    rwa [tsum_fintype, Fin.sum_univ_two] at this
  have hp0 (j : Fin 2) : 0 < p j := by
    refine div_pos (Real.exp_pos _) ?_
    rw [tsum_fintype]
    exact Finset.sum_pos (fun j _ ↦ Real.exp_pos (-β * E j)) Finset.univ_nonempty
  have hS : gibbsVariance H β pauliX = 1 := by
    rw [gibbsVariance_eq hH hX, thermalNoise, thermalMean, tsum_fintype, tsum_fintype,
      Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, hI0, hI01, hI10, hd]
    linear_combination hp
  have hδ0 : E 1 - E 0 ≠ 0 := sub_ne_zero.2 hE.symm
  have hχeq : χ = 2 * (p 0 - p 1) / (E 1 - E 0) := by
    simp only [χ, gibbsStaticResponse, staticResponse, crossResponse, equalEnergyNoise,
      thermalMean, tsum_fintype, Fintype.sum_prod_type, Fin.sum_univ_two, hI0, hI01, hI10, hd]
    have hE1 : ¬ hH.eigenvalues 0 = hH.eigenvalues 1 := hE
    have hE2 : ¬ hH.eigenvalues 1 = hH.eigenvalues 0 := hE.symm
    simp only [hE1, hE2, ite_true, ite_false]
    change _ + (p 0 - p 1) * 1 / (E 1 - E 0) + ((p 1 - p 0) * 1 / (E 0 - E 1) + _) + _ = _
    have : E 0 - E 1 ≠ 0 := sub_ne_zero.2 hE
    field_simp
    ring
  have hm : 2 * gibbsEnergyMoment H β pauliX = 2 * (p 0 - p 1) * (E 1 - E 0) := by
    have h := (gibbsEnergyMoment_hasSum hH hX β).tsum_eq
    rw [← h, tsum_fintype, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, pairedMoment, hI0, hI01, hI10]
    change _ + (p 0 - p 1) * ((E 1 - E 0) * 1) + ((p 1 - p 0) * ((E 0 - E 1) * 1) + _) = _
    ring
  have hchi2 : χ * (E 1 - E 0) = 2 * (p 0 - p 1) := by
    rw [hχeq, div_mul_cancel₀ _ hδ0]
  refine ⟨hne, hχ, hS, ?_, ?_, ?_⟩
  · rw [hm, ← hchi2, show χ * (E 1 - E 0) * (E 1 - E 0) / χ = Δ ^ 2 by
      rw [← hδ]; field_simp, Real.sqrt_sq hΔ.le]
  · rw [hS]
    have h1 := hp0 0
    have h2 := hp0 1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hδ with h | h <;> rw [h] at hchi2 <;> linarith
  · rcases hE.lt_or_gt with h | h
    · refine ⟨0, fun i hi ↦ ?_, by rw [hone, hd]; norm_num⟩
      obtain rfl : i = 1 := by omega
      exact h
    · refine ⟨1, fun i hi ↦ ?_, by rw [hone, hd]; norm_num⟩
      obtain rfl : i = 0 := by omega
      exact h

end Matrices

/-- Dropping the equal-energy term breaks the upper bound. For levels `0, 1`
and the observable with rows `(1, 1)` and `(1, -1)`, the noise exceeds the
upper bound formed with the response of the unequal pairs alone, at every
positive `β`, although that response is positive. -/
theorem equal_energy_term_needed {β : ℝ} (hβ : 0 < β) :
    let E : Fin 2 → ℝ := ![0, 1]
    let ρ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
    let I : Fin 2 → Fin 2 → ℝ := fun j k ↦ ρ j k ^ 2
    let m₁ := (∑ i, pairedMoment E β I i) / 2
    let χ' := crossResponse E β I
    0 < χ' ∧ χ' / 2 * noiseKernel β √(2 * m₁ / χ') < thermalNoise E β I (fun j ↦ ρ j j) := by
  intro E ρ I m₁ χ'
  let t := gibbsProbability E β 0 - gibbsProbability E β 1
  have hsum : gibbsProbability E β 0 + gibbsProbability E β 1 = 1 := by
    have := (gibbs_probability_sum E β Summable.of_finite).2
    rwa [tsum_fintype, Fin.sum_univ_two] at this
  have hp1 : 0 < gibbsProbability E β 1 := by
    refine div_pos (Real.exp_pos _) ?_
    rw [tsum_fintype]
    exact Finset.sum_pos (fun j _ ↦ Real.exp_pos (-β * E j)) Finset.univ_nonempty
  have hc : t * Real.coth (β / 2) = 1 := by
    have h := gibbs_coth E hβ (j := 0) (k := 1) (by simp [E])
    rw [hsum] at h
    simpa [E] using h
  have hcoth : 0 < Real.coth (β / 2) := Real.coth_pos_of_pos (by positivity)
  have ht : 0 < t := by
    by_contra h
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h)) hcoth.le]
  have ht1 : t < 1 := by
    simp only [t]
    linarith
  have hχ : χ' = 2 * t := by
    simp only [χ', crossResponse, tsum_fintype, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp [E, I, ρ, t]
    ring
  have hm : m₁ = t := by
    simp only [m₁, pairedMoment, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp [E, I, ρ, t]
  have hS : thermalNoise E β I (fun j ↦ ρ j j) = 2 - t ^ 2 := by
    simp only [thermalNoise, thermalMean, tsum_fintype, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp [I, ρ, t]
    linear_combination 2 * hsum
  refine ⟨by rw [hχ]; positivity, ?_⟩
  rw [hS, hχ, hm, div_self (by positivity), Real.sqrt_one, noiseKernel_of_ne one_ne_zero]
  have : 2 * t / 2 * (1 * Real.coth (β * 1 / 2)) = 1 := by
    rw [mul_one, one_mul, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), hc]
  rw [this]
  nlinarith

/-- The ceiling needs the unequal-energy response. For levels `0, 1` and the
observable with rows `(1, 1)` and `(1, -1)`, the root mean square gap formed
with the full response, equal-energy term included, is below one at every
positive `β`, although every pair of different levels is one apart. -/
theorem full_response_ceiling_fails {β : ℝ} (hβ : 0 < β) :
    let E : Fin 2 → ℝ := ![0, 1]
    let ρ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
    let I : Fin 2 → Fin 2 → ℝ := fun j k ↦ ρ j k ^ 2
    let m₁ := (∑ i, pairedMoment E β I i) / 2
    let χ := staticResponse E β I (fun j ↦ ρ j j)
    √(2 * m₁ / χ) < 1 ∧ ∀ j k, E j < E k → E k - E j = 1 := by
  intro E ρ I m₁ χ
  let t := gibbsProbability E β 0 - gibbsProbability E β 1
  have hsum : gibbsProbability E β 0 + gibbsProbability E β 1 = 1 := by
    have := (gibbs_probability_sum E β Summable.of_finite).2
    rwa [tsum_fintype, Fin.sum_univ_two] at this
  have hp (j : Fin 2) : 0 < gibbsProbability E β j := by
    refine div_pos (Real.exp_pos _) ?_
    rw [tsum_fintype]
    exact Finset.sum_pos (fun j _ ↦ Real.exp_pos (-β * E j)) Finset.univ_nonempty
  have ht : 0 ≤ t := sub_nonneg.2 (gibbs_probability_antitone E hβ.le (by simp [E]))
  have ht1 : 0 < 1 - t ^ 2 := by
    have : 1 - t ^ 2 = 4 * (gibbsProbability E β 0 * gibbsProbability E β 1) := by
      simp only [t]
      linear_combination (-(gibbsProbability E β 0 + gibbsProbability E β 1) - 1) * hsum
    rw [this]
    exact mul_pos four_pos (mul_pos (hp 0) (hp 1))
  have hχ : χ = 2 * t + β * (1 - t ^ 2) := by
    simp only [χ, staticResponse, crossResponse, equalEnergyNoise, thermalMean, tsum_fintype,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    simp [E, I, ρ, t]
    linear_combination β * hsum
  have hm : m₁ = t := by
    simp only [m₁, pairedMoment, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp [E, I, ρ, t]
  have hpos : 0 < β * (1 - t ^ 2) := mul_pos hβ ht1
  refine ⟨?_, fun j k h ↦ ?_⟩
  · rw [Real.sqrt_lt' one_pos, one_pow, hm, hχ, div_lt_one (by linarith)]
    linarith
  · fin_cases j <;> fin_cases k <;> simp [E] at h ⊢
    linarith

/-! ## Interacting gas in a wall sector -/

section WallSector

open BECBosonicSectors BECMicroscopicDensity BECMicroscopicPotential
open scoped ContDiff

variable {T : ℝ} {N : ℕ}

private theorem wallDensity_symm (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (u v : BosonicHilbert 0 (T / 2) N) :
    inner ℂ (wallDensity T N f hf u) v = inner ℂ u (wallDensity T N f hf v) := by
  have h := sectorPotential_symmetric 0 (T / 2) N f (fun _ ↦ 0) hf contDiff_const u v
  change inner ℂ (sectorPotential 0 (T / 2) N f (fun _ ↦ 0) hf contDiff_const u) v =
    inner ℂ u (sectorPotential 0 (T / 2) N f (fun _ ↦ 0) hf contDiff_const v) at h
  simpa only [wallDensity, sectorPotential_no_pair] using h

/-- Diagonal elements of the wall density in the interacting eigenbasis. -/
def wallDiagonal (basis : HilbertBasis ι ℂ (BosonicHilbert 0 (T / 2) N)) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (j : ι) : ℝ :=
  (inner ℂ (basis j) (wallDensity T N f hf (basis j))).re

variable [Fact (0 < T)] {a : ℝ} {odd : Bool} {V U : ℝ → ℝ}
    {hV : ContDiff ℝ ∞ V} {hU : ContDiff ℝ ∞ U} {hEven : Function.Even U}

omit [Fact (0 < T)] in
private theorem exists_bound {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ A, ∀ t ∈ Set.Icc 0 (T / 2), |g t| ≤ A :=
  isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn

/-- The paired first moment of the wall density is twice `a` times the thermal
average of the summed `f'²`. The bound on `f'` that
`BECResponseTail.wall_paired_first_moment` takes as a hypothesis holds for every
smooth `f` on the closed interval. -/
theorem wall_first_moment_eq [Nonempty ι]
    (spec : WallSpectrum T N a odd V U hV hU hEven ι)
    {β : ℝ} (hβ : 0 < β) (ha : 0 ≤ a) {f : ℝ → ℝ} {hf : ContDiff ℝ ∞ f}
    (form : WallFormPremises spec β f hf) :
    HasSum (fun i ↦ firstMoment (upwardGap spec.energy i)
      (upwardWeight spec.energy (gibbsProbability spec.energy β)
        (intensity spec.basis (wallDensity T N f hf)) i))
      (2 * a * ∑' j, gibbsProbability spec.energy β j *
        gradientExpectation T N f hf (spec.basis j)) := by
  obtain ⟨C, hC⟩ := exists_bound (T := T) (hf.continuous_deriv (by simp))
  have h := wall_paired_first_moment spec hβ ha form hC
  exact h.2.1 ▸ h.1.hasSum

private theorem wall_inputs [Nonempty ι]
    (spec : WallSpectrum T N a odd V U hV hU hEven ι)
    {β : ℝ} (hZ : Summable (boltzmann spec.energy β)) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    let I := intensity spec.basis (wallDensity T N f hf)
    (∀ j k, I j k = I k j) ∧ (∀ j, I j j = wallDiagonal spec.basis f hf j ^ 2) ∧
      (∀ j, HasSum (I j) (‖wallDensity T N f hf (spec.basis j)‖ ^ 2)) ∧
      Summable (fun i : ι × ι ↦ gibbsProbability spec.energy β i.1 * I i.1 i.2) := by
  intro I
  let F := wallDensity T N f hf
  let p := gibbsProbability spec.energy β
  have hp := gibbs_probability_sum spec.energy β hZ
  have hp0 : ∀ j, 0 ≤ p j := gibbs_nonneg _ _
  have hI (j k : ι) : 0 ≤ I j k := sq_nonneg _
  have hconj (j k : ι) : inner ℂ (spec.basis k) (F (spec.basis j)) =
      star (inner ℂ (spec.basis j) (F (spec.basis k))) := by
    rw [← wallDensity_symm f hf (spec.basis k) (spec.basis j)]
    exact (inner_conj_symm _ _).symm
  have hsymm (j k : ι) : I j k = I k j := by
    change ‖inner ℂ (spec.basis k) (F (spec.basis j))‖ ^ 2 =
      ‖inner ℂ (spec.basis j) (F (spec.basis k))‖ ^ 2
    rw [hconj, norm_star]
  have hdiag (j : ι) : I j j = wallDiagonal spec.basis f hf j ^ 2 := by
    have him : (inner ℂ (spec.basis j) (F (spec.basis j))).im = 0 := by
      have := congrArg Complex.im (hconj j j)
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    change ‖inner ℂ (spec.basis j) (F (spec.basis j))‖ ^ 2 =
      (inner ℂ (spec.basis j) (F (spec.basis j))).re ^ 2
    rw [Complex.sq_norm, Complex.normSq_apply, him]
    ring
  have hrow (j : ι) : HasSum (I j) (‖F (spec.basis j)‖ ^ 2) := by
    change HasSum (fun k ↦ ‖inner ℂ (spec.basis k) (F (spec.basis j))‖ ^ 2) _
    have h := lp.hasSum_norm (p := 2) (by norm_num) (spec.basis.repr (F (spec.basis j)))
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two,
      spec.basis.repr.norm_map, spec.basis.repr_apply_apply] using h
  obtain ⟨A, hA⟩ := exists_bound (T := T) hf.continuous
  have hbound (j : ι) : ‖F (spec.basis j)‖ ^ 2 ≤ ((N : ℝ) * A) ^ 2 := by
    have h := sectorDensity_norm_le 0 (T / 2) N (realProfile f) (realProfile_smooth f hf) A
      (fun s hs ↦ by simpa only [realProfile, Complex.norm_real, Real.norm_eq_abs] using hA s hs)
      (spec.basis j)
    rw [spec.basis.orthonormal.norm_eq_one, mul_one] at h
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h)).mpr h
  refine ⟨hsymm, hdiag, hrow, (summable_prod_of_nonneg fun i ↦ mul_nonneg (hp0 _) (hI _ _)).2
    ⟨fun j ↦ ((hrow j).summable.mul_left (p j)), ?_⟩⟩
  refine Summable.of_nonneg_of_le (fun j ↦ tsum_nonneg fun k ↦ mul_nonneg (hp0 _) (hI _ _))
    (fun j ↦ ?_) (hp.1.mul_right (((N : ℝ) * A) ^ 2))
  rw [((hrow j).mul_left (p j)).tsum_eq]
  exact mul_le_mul_of_nonneg_left (hbound j) (hp0 j)

private theorem wall_moment_half [Nonempty ι]
    (spec : WallSpectrum T N a odd V U hV hU hEven ι)
    {β : ℝ} (hβ : 0 < β) (ha : 0 ≤ a) {f : ℝ → ℝ} {hf : ContDiff ℝ ∞ f}
    (form : WallFormPremises spec β f hf) :
    HasSum (pairedMoment spec.energy β (intensity spec.basis (wallDensity T N f hf)))
      (2 * ((∑' i, firstMoment (upwardGap spec.energy i) (upwardWeight spec.energy
        (gibbsProbability spec.energy β) (intensity spec.basis (wallDensity T N f hf)) i)) /
          2)) := by
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  exact pairedMoment_hasSum (wall_inputs spec form.heatTrace hf).1
    (wall_first_moment_eq spec hβ ha form).summable.hasSum

/-- The wall density has a positive unequal-energy response exactly when it
connects two levels of different energy, and the full response is then positive
as well. -/
theorem wall_crossResponse_pos_iff [Nonempty ι]
    (spec : WallSpectrum T N a odd V U hV hU hEven ι)
    {β : ℝ} (hβ : 0 < β) (ha : 0 ≤ a) {f : ℝ → ℝ} {hf : ContDiff ℝ ∞ f}
    (form : WallFormPremises spec β f hf) :
    let I := intensity spec.basis (wallDensity T N f hf)
    (0 < crossResponse spec.energy β I ↔
      ∃ j k, spec.energy j < spec.energy k ∧ 0 < I j k) ∧
      crossResponse spec.energy β I ≤
        staticResponse spec.energy β I (wallDiagonal spec.basis f hf) := by
  intro I
  obtain ⟨hsymm, hdiag, -, hsum⟩ := wall_inputs spec form.heatTrace hf
  have hM := wall_moment_half spec hβ ha form
  exact ⟨crossResponse_pos_iff hβ form.heatTrace (fun _ _ ↦ sq_nonneg _) hsymm hdiag hsum hM,
    crossResponse_le_staticResponse hβ form.heatTrace (fun _ _ ↦ sq_nonneg _) hsymm hdiag hsum hM⟩

/-- The wall-sector density noise and static response obey the two-sided bound
in the canonical state at fixed particle number `N` in one wall sector. The
noise is `∑ p_j ‖ρ e_j‖² - (∑ p_j ⟨ρ⟩_j)²` in the interacting eigenbasis, and the
response includes the equal-energy term.

The assumed inputs are those of `wall_paired_first_moment`. `WallSpectrum` gives
a complete eigenbasis of the interacting Hamiltonian. `WallFormPremises` gives
the energy shift, the heat trace, the summable first energy, the form expansion
and the kinetic product rule. They are not proved here for an interacting gas.
`WallSectorExample` constructs them for one free particle between Dirichlet
walls. Under these hypotheses all the sums in the statement converge.

Here `M` is twice the first moment. It equals `2a` times the thermal average of
`∑ f'²` over the particles, which is at most `2 a N C²`. `χ` still depends on the
state. If the pairs of different energy respond, some density transition has a
positive energy at most `√(M/χ')`, itself at most `√(2 a N C²/χ')`. -/
theorem wall_noise_bounds [Nonempty ι]
    (spec : WallSpectrum T N a odd V U hV hU hEven ι)
    {β : ℝ} (hβ : 0 < β) (ha : 0 ≤ a) {f : ℝ → ℝ} {hf : ContDiff ℝ ∞ f}
    (form : WallFormPremises spec β f hf) {C : ℝ}
    (hC : ∀ t ∈ Set.Icc 0 (T / 2), |deriv f t| ≤ C) :
    let I := intensity spec.basis (wallDensity T N f hf)
    let d := wallDiagonal spec.basis f hf
    let p := gibbsProbability spec.energy β
    let S := (∑' j, p j * ‖wallDensity T N f hf (spec.basis j)‖ ^ 2) - (∑' j, p j * d j) ^ 2
    let χ := staticResponse spec.energy β I d
    let χ' := crossResponse spec.energy β I
    let M := ∑' i, firstMoment (upwardGap spec.energy i) (upwardWeight spec.energy p I i)
    M = 2 * a * ∑' j, p j * gradientExpectation T N f hf (spec.basis j) ∧
      χ / β ≤ S ∧ S ≤ χ / 2 * noiseKernel β √(M / χ) ∧
      S ≤ χ / 2 * noiseKernel β √(2 * a * N * C ^ 2 / χ) ∧
      (0 < χ' → (∃ j k, spec.energy j < spec.energy k ∧ 0 < I j k ∧
        spec.energy k - spec.energy j ≤ √(M / χ')) ∧
          √(M / χ') ≤ √(2 * a * N * C ^ 2 / χ')) := by
  intro I d p S χ χ' M
  have hI (j k : ι) : 0 ≤ I j k := sq_nonneg _
  obtain ⟨hsymm, hdiag, hrow, hsum⟩ := wall_inputs spec form.heatTrace hf
  have hSeq : thermalNoise spec.energy β I d = S := by
    simp only [thermalNoise, S, thermalMean]
    rw [hsum.tsum_prod]
    congr 1
    exact tsum_congr fun j ↦ ((hrow j).mul_left (p j)).tsum_eq
  have hMle : M ≤ 2 * a * N * C ^ 2 := (wall_paired_first_moment spec hβ ha form hC).2.2
  have hM : HasSum (pairedMoment spec.energy β I) (2 * (M / 2)) :=
    wall_moment_half spec hβ ha form
  obtain ⟨hχ, hlow, hup⟩ := gibbs_noise_bounds hβ form.heatTrace hI hsymm hdiag hsum hM
  rw [hSeq] at hlow hup
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at hup
  refine ⟨(wall_first_moment_eq spec hβ ha form).tsum_eq, hlow, hup, hup.trans ?_, fun hpos ↦ ?_⟩
  · refine mul_le_mul_of_nonneg_left (noiseKernel_mono hβ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt ?_)) (div_nonneg hχ zero_le_two)
    exact div_le_div_of_nonneg_right hMle hχ
  · obtain ⟨j, k, h1, h2, h3⟩ :=
      gibbs_exists_transition hβ form.heatTrace hI hsymm hdiag hsum hM hpos
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h3
    exact ⟨⟨j, k, h1, h2, h3⟩, Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hMle hpos.le)⟩

/-- Inverse-temperature window for the wall sector, under the assumptions of
`wall_noise_bounds` and a positive static response. The gap `ε` uses the exact
first moment, so no bound on `f'` enters. A density that connects two levels of
different energy has a positive response (`wall_crossResponse_pos_iff`). -/
theorem wall_beta_window [Nonempty ι]
    (spec : WallSpectrum T N a odd V U hV hU hEven ι)
    {β : ℝ} (hβ : 0 < β) (ha : 0 ≤ a) {f : ℝ → ℝ} {hf : ContDiff ℝ ∞ f}
    (form : WallFormPremises spec β f hf)
    (hχ : 0 < staticResponse spec.energy β (intensity spec.basis (wallDensity T N f hf))
      (wallDiagonal spec.basis f hf)) :
    let p := gibbsProbability spec.energy β
    let S := (∑' j, p j * ‖wallDensity T N f hf (spec.basis j)‖ ^ 2) -
      (∑' j, p j * wallDiagonal spec.basis f hf j) ^ 2
    let χ := staticResponse spec.energy β (intensity spec.basis (wallDensity T N f hf))
      (wallDiagonal spec.basis f hf)
    let ε := √(2 * a * (∑' j, p j * gradientExpectation T N f hf (spec.basis j)) / χ)
    χ / S ≤ β ∧ (0 < ε → χ * ε / 2 < S → β ≤ 2 / ε * Real.artanh (χ * ε / (2 * S))) := by
  intro p S χ ε
  obtain ⟨C, hC⟩ := exists_bound (T := T) (hf.continuous_deriv (by simp))
  obtain ⟨hM, hlow, hup, -⟩ := wall_noise_bounds spec hβ ha form hC
  rw [hM] at hup
  exact beta_window hβ hχ hlow hup

end WallSector

end

end SKEFTHawking.DKMBootstrap.SumRuleThermometer
