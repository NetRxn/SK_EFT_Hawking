import SKEFTHawking.Carrollian.VirasoroExtension
import SKEFTHawking.Carrollian.BMSAlgebra

/-!
# The Virasoro cocycle: class, kernel and integral formula

For the cocycle `c(L_m, L_n) = δ_{m+n,0} (m³ - m)/12` of `Carrollian/WittAlgebra.lean`:

* `wittCocycle_eq_class_smul_add`: **every 2-cocycle `ω` of the Witt algebra** is
  `wittClass ω · c` plus a coboundary, with the explicit coefficient
  `wittClass ω = 2 ω(L₂, L₋₂) - 4 ω(L₁, L₋₁)`.
* `coboundary_iff_wittClass_eq_zero`: `ω` is a coboundary exactly when this number is zero.
* `wittCocycle_not_coboundary`, `virasoroExtension_not_split`: `c` is not a coboundary, and the
  extension `0 → ℝ → Vir → Witt → 0` has no Lie algebra section.
* `wittCocycle_L_eq_zero_iff`, `ker_wittCocycle`: `c(L_m, ·) = 0` exactly for `m ∈ {-1, 0, 1}`, and
  the kernel of `c` is the span of `L₋₁, L₀, L₁`.
* `wittCocycle_eq_integral`: the integral formula on the circle.
* `bmsMixedCocycle_isCocycle`, `bmsMixedCocycle_not_coboundary`: the same form with a
  supertranslation in one slot is a 2-cocycle of the BMS₃-type algebra, and not a coboundary.

## The sign in the integral formula

`L_n = -t^(n+1) d/dt` with `t = e^{iθ}` is the vector field `i e^{inθ} d/dθ`. This choice, and not
`e^{inθ} d/dθ`, satisfies `[L_m, L_n] = (m - n) L_{m+n}` for the bracket `f g' - f' g`
(`wittField_lie`). With it

`c(f, g) = 1/12 · 1/(2πi) · ∮ (f''' + f') g dθ`.

Since `1/(2πi) = -i/(2π)`, the prefactor is `-i/(2π)` when `f` and `g` are the vector fields
themselves. The prefactor `+i/(2π)` belongs to the bare modes `e^{imθ}` without the factor `i`
(`cocycle_L_eq_integral_modes`).

## Credit and scope

The cocycle is due to I. M. Gelfand and D. B. Fuks, and the algebra carries the name of
M. A. Virasoro (from memory). The Witt algebra here is the algebraic one, with finitely many modes
and real coefficients. That `f''' + f'` is the linear part of the Schwarzian derivative on the
circle is a remark and is not proved here. The mixed cocycle is a statement about the algebra.
Whether a horizon has a nonzero central charge of this kind is not decided here. No novelty is
claimed.
-/

set_option autoImplicit false

noncomputable section

namespace SKEFTHawking.Carrollian

open WittAlgebra

/-! ## Induction on modes -/

private theorem mode_induction {P : WittAlgebra → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hL : ∀ (a : ℝ) (n : ℤ), P (a • L n))
    (x : WittAlgebra) : P x := by
  refine Finsupp.induction_linear (motive := P) x h0 (fun f g hf hg ↦ hadd f g hf hg) fun n a ↦ ?_
  have h : (Finsupp.single n a : ℤ →₀ ℝ) = (a • L n : WittAlgebra) := single_smul n a
  rw [h]
  exact hL a n

private theorem linear_ext_L {φ ψ : WittAlgebra →ₗ[ℝ] ℝ} (h : ∀ n, φ (L n) = ψ (L n)) : φ = ψ := by
  ext x
  induction x using mode_induction with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hL a n => rw [map_smul, map_smul, h]

private theorem bilinear_ext_L {ω η : WittAlgebra →ₗ[ℝ] WittAlgebra →ₗ[ℝ] ℝ}
    (h : ∀ m n, ω (L m) (L n) = η (L m) (L n)) (x y : WittAlgebra) : ω x y = η x y := by
  have h1 (m : ℤ) : ω (L m) = η (L m) := linear_ext_L (h m)
  induction x using mode_induction with
  | h0 => simp
  | hadd x z hx hz => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hz]
  | hL a n => rw [map_smul, map_smul, h1]

/-! ## Every cocycle is a multiple of `wittCocycle` up to a coboundary -/

/-- The coefficient of `wittCocycle` in a 2-cocycle `ω`. It vanishes on coboundaries and is `1` on
`wittCocycle`. -/
def wittClass (ω : WittAlgebra →ₗ[ℝ] WittAlgebra →ₗ[ℝ] ℝ) : ℝ :=
  2 * ω (L 2) (L (-2)) - 4 * ω (L 1) (L (-1))

/-- The linear form whose coboundary is subtracted: `L₀ ↦ ω(L₁, L₋₁)/2`, and
`L_n ↦ -ω(L₀, L_n)/n` for `n ≠ 0`. -/
def wittPotential (ω : WittAlgebra →ₗ[ℝ] WittAlgebra →ₗ[ℝ] ℝ) : WittAlgebra →ₗ[ℝ] ℝ :=
  (Finsupp.lift ℝ ℝ ℤ fun n ↦ if n = 0 then ω (L 1) (L (-1)) / 2 else -ω (L 0) (L n) / n :
    (ℤ →₀ ℝ) →ₗ[ℝ] ℝ)

private theorem wittPotential_L (ω : WittAlgebra →ₗ[ℝ] WittAlgebra →ₗ[ℝ] ℝ) (n : ℤ) :
    wittPotential ω (L n) = if n = 0 then ω (L 1) (L (-1)) / 2 else -ω (L 0) (L n) / n := by
  change (Finsupp.lift ℝ ℝ ℤ _) (Finsupp.single n 1) = _
  rw [Finsupp.lift_apply, Finsupp.sum_single_index (by simp), one_smul]

/-- The class of `wittCocycle` itself is `1`. -/
theorem wittClass_wittCocycle : wittClass wittCocycle = 1 := by
  rw [wittClass, cocycle_L, cocycle_L]
  norm_num

/-- The class of a coboundary is zero. -/
theorem wittClass_eq_zero_of_coboundary {ω : WittAlgebra →ₗ[ℝ] WittAlgebra →ₗ[ℝ] ℝ}
    {φ : WittAlgebra →ₗ[ℝ] ℝ} (h : ∀ x y, ω x y = φ ⁅x, y⁆) : wittClass ω = 0 := by
  rw [wittClass, h, h, lie_L, lie_L, map_smul, map_smul]
  norm_num
  ring

section Uniqueness

variable {ω : WittAlgebra →ₗ[ℝ] WittAlgebra →ₗ[ℝ] ℝ}

private theorem normalized_eq (hskew : ∀ x y, ω x y = -ω y x)
    (hcoc : ∀ x y z, ω x ⁅y, z⁆ = ω ⁅x, y⁆ z + ω y ⁅x, z⁆)
    (h0 : ∀ n, ω (L 0) (L n) = 0) (h1 : ω (L 1) (L (-1)) = 0) (m n : ℤ) :
    ω (L m) (L n) = 2 * ω (L 2) (L (-2)) * wittCocycle (L m) (L n) := by
  have hne (m n : ℤ) (h : m + n ≠ 0) : ω (L m) (L n) = 0 := by
    have := hcoc (L 0) (L m) (L n)
    simp only [lie_L, map_smul, LinearMap.smul_apply, smul_eq_mul, h0, zero_add, Int.cast_zero,
      mul_zero] at this
    have hr : (m : ℝ) + n ≠ 0 := by exact_mod_cast h
    exact (mul_eq_zero.mp (by linear_combination this : ((m : ℝ) + n) * ω (L m) (L n) = 0)
      ).resolve_left hr
  have hrec (k : ℤ) : ((k : ℝ) - 1) * ω (L (k + 1)) (L (-(k + 1))) =
      (k + 2) * ω (L k) (L (-k)) := by
    have := hcoc (L k) (L 1) (L (-(k + 1)))
    simp only [lie_L, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
    rw [show (1 : ℤ) + -(k + 1) = -k by ring, show k + -(k + 1) = -1 by ring, h1] at this
    push_cast at this
    linear_combination -this
  have hpos (k : ℕ) : ω (L ((k : ℤ) + 2)) (L (-((k : ℤ) + 2))) =
      ω (L 2) (L (-2)) * (((k : ℝ) + 2) ^ 3 - (k + 2)) / 6 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have h := hrec ((k : ℤ) + 2)
      rw [ih] at h
      push_cast at h ⊢
      rw [show (k : ℤ) + 1 + 2 = k + 2 + 1 by ring]
      have hk : (k : ℝ) + 2 - 1 ≠ 0 := by
        have : (0 : ℝ) ≤ k := k.cast_nonneg
        exact ne_of_gt (by linarith)
      refine mul_left_cancel₀ hk (h.trans ?_)
      ring
  have hnat (k : ℕ) : ω (L (k : ℤ)) (L (-(k : ℤ))) =
      ω (L 2) (L (-2)) * ((k : ℝ) ^ 3 - k) / 6 := by
    rcases k with _ | _ | k
    · simpa using h0 0
    · simpa using h1
    · have := hpos k
      push_cast
      rw [show (k : ℤ) + 1 + 1 = k + 2 by ring, this]
      ring
  rw [cocycle_L]
  split_ifs with h
  · obtain rfl : n = -m := by omega
    obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
    · rw [hnat]; push_cast; ring
    · rw [neg_neg, hskew, hnat]; push_cast; ring
  · rw [hne m n h, mul_zero]

/-- **Every 2-cocycle of the Witt algebra is a multiple of the Virasoro cocycle plus a
coboundary.** The coefficient is `wittClass ω = 2 ω(L₂, L₋₂) - 4 ω(L₁, L₋₁)` and the linear form is
`wittPotential ω`. The hypotheses are those of an element of Mathlib's `twoCocycle` with trivial
coefficients. -/
theorem wittCocycle_eq_class_smul_add (halt : ∀ x, ω x x = 0)
    (hcoc : ∀ x y z, ω x ⁅y, z⁆ = ω ⁅x, y⁆ z + ω y ⁅x, z⁆) (x y : WittAlgebra) :
    ω x y = wittClass ω * wittCocycle x y + wittPotential ω ⁅x, y⁆ := by
  have hskew (x y : WittAlgebra) : ω x y = -ω y x := by
    have h := halt (x + y)
    simp only [map_add, LinearMap.add_apply, halt] at h
    linarith
  let β : WittAlgebra →ₗ[ℝ] WittAlgebra →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y ↦ wittPotential ω ⁅x, y⁆) (by simp) (by simp) (by simp) (by simp)
  have hβ (x y : WittAlgebra) : β x y = wittPotential ω ⁅x, y⁆ := rfl
  have key (m n : ℤ) := normalized_eq (ω := ω - β)
    (fun x y ↦ by
      simp only [LinearMap.sub_apply, hβ]
      rw [hskew x y, ← lie_skew x y, map_neg]; ring)
    (fun x y z ↦ by
      simp only [LinearMap.sub_apply, hβ]
      rw [hcoc x y z, leibniz_lie x y z, map_add]; ring)
    (fun n ↦ by
      simp only [LinearMap.sub_apply, hβ]
      rw [lie_L, map_smul, zero_add, wittPotential_L]
      split_ifs with h
      · subst h; simp [halt]
      · have : (n : ℝ) ≠ 0 := by exact_mod_cast h
        simp only [Int.cast_zero, smul_eq_mul]
        field_simp
        ring)
    (by
      simp only [LinearMap.sub_apply, hβ]
      rw [lie_L, map_smul, show (1 : ℤ) + -1 = 0 by ring, wittPotential_L, ite_eq_left rfl]
      norm_num
      ring) m n
  have hc : 2 * (ω - β) (L 2) (L (-2)) = wittClass ω := by
    simp only [LinearMap.sub_apply, hβ]
    rw [lie_L, map_smul, show (2 : ℤ) + -2 = 0 by ring, wittPotential_L, ite_eq_left rfl, wittClass]
    norm_num
    ring
  rw [hc] at key
  have := bilinear_ext_L (ω := ω - β) (η := wittClass ω • wittCocycle)
    (fun m n ↦ by rw [key]; rfl) x y
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hβ] at this
  linarith

/-- **A 2-cocycle is a coboundary exactly when its class is zero.** -/
theorem coboundary_iff_wittClass_eq_zero (halt : ∀ x, ω x x = 0)
    (hcoc : ∀ x y z, ω x ⁅y, z⁆ = ω ⁅x, y⁆ z + ω y ⁅x, z⁆) :
    (∃ φ : WittAlgebra →ₗ[ℝ] ℝ, ∀ x y, ω x y = φ ⁅x, y⁆) ↔ wittClass ω = 0 := by
  constructor
  · rintro ⟨φ, h⟩
    exact wittClass_eq_zero_of_coboundary h
  · intro h
    refine ⟨wittPotential ω, fun x y ↦ ?_⟩
    rw [wittCocycle_eq_class_smul_add halt hcoc x y, h]
    ring

end Uniqueness

/-! ## The Virasoro extension does not split -/

/-- **The Virasoro cocycle is not a coboundary.** -/
theorem wittCocycle_not_coboundary :
    ¬ ∃ φ : WittAlgebra →ₗ[ℝ] ℝ, ∀ x y, wittCocycle x y = φ ⁅x, y⁆ := fun ⟨_, h⟩ ↦
  one_ne_zero (wittClass_wittCocycle.symm.trans (wittClass_eq_zero_of_coboundary h))

/-- **The Virasoro extension does not split**: no Lie algebra homomorphism from the Witt algebra to
the middle term is a section of the projection. -/
theorem virasoroExtension_not_split :
    ¬ ∃ s : WittAlgebra →ₗ⁅ℝ⁆ virasoroExtension.L, ∀ x, virasoroExtension.proj (s x) = x := by
  rintro ⟨s, hs⟩
  let p : LieAlgebra.ofTwoCocycle wittTwoCocycle →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ z.carrier.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let s' : WittAlgebra →ₗ[ℝ] LieAlgebra.ofTwoCocycle wittTwoCocycle := s.toLinearMap
  refine wittCocycle_not_coboundary ⟨p ∘ₗ s', fun x y ↦ ?_⟩
  have h1 (x : WittAlgebra) : (s' x).carrier.1 = x := hs x
  have h2 : s' ⁅x, y⁆ = ⁅s' x, s' y⁆ := s.map_lie x y
  change _ = (s' ⁅x, y⁆).carrier.2
  rw [h2]
  change _ = wittCocycle (s' x).carrier.1 (s' y).carrier.1 + (0 : ℝ) - (0 : ℝ)
  rw [h1, h1]
  ring

/-! ## The kernel -/

/-- **The cocycle vanishes in the first slot exactly for the three Möbius generators.** -/
theorem wittCocycle_L_eq_zero_iff (m : ℤ) :
    wittCocycle (L m) = 0 ↔ m = -1 ∨ m = 0 ∨ m = 1 := by
  constructor
  · intro h
    have h1 := LinearMap.congr_fun h (L (-m))
    rw [cocycle_L, ite_eq_left (by ring), LinearMap.zero_apply] at h1
    have h2 : ((m + 1) * (m * (m - 1)) : ℤ) = 0 := by
      have : (((m + 1) * (m * (m - 1)) : ℤ) : ℝ) = 0 := by push_cast; linear_combination 12 * h1
      exact_mod_cast this
    simp only [mul_eq_zero] at h2
    omega
  · rintro (rfl | rfl | rfl) <;>
      refine linear_ext_L fun n ↦ ?_ <;> rw [cocycle_L] <;> norm_num

/-- The coefficient of `L_n`. -/
private def modeCoeff (n : ℤ) : WittAlgebra →ₗ[ℝ] ℝ :=
  (FunLike.evalLinearMap ℝ (ℤ →₀ ℝ) n : (ℤ →₀ ℝ) →ₗ[ℝ] ℝ)

private theorem modeCoeff_L (n k : ℤ) : modeCoeff n (L k) = if k = n then 1 else 0 := by
  change (Finsupp.single k (1 : ℝ) : ℤ →₀ ℝ) n = _
  rw [Finsupp.single_apply]
  split_ifs <;> first | rfl | omega

private theorem wittCocycle_neg_mode (x : WittAlgebra) (n : ℤ) :
    wittCocycle x (L (-n)) = modeCoeff n x * (((n : ℝ) ^ 3 - n) / 12) := by
  induction x using mode_induction with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add, add_mul]
  | hL a k =>
    rw [map_smul, LinearMap.smul_apply, cocycle_L, map_smul, modeCoeff_L]
    by_cases h : k = n
    · subst h; simp
    · simp [h, show ¬ k + -n = 0 by omega]

private theorem mem_of_modes (S : Submodule ℝ WittAlgebra) (x : WittAlgebra)
    (h : ∀ n, modeCoeff n x ≠ 0 → L n ∈ S) : x ∈ S := by
  have key (y : ℤ →₀ ℝ) :
      (y : WittAlgebra) = ∑ n ∈ y.support, (modeCoeff n y • L n : WittAlgebra) := by
    conv_lhs => rw [← Finsupp.sum_single y]
    exact Finset.sum_congr rfl fun n _ ↦ single_smul n (y n)
  rw [key x]
  exact Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _ (h n (Finsupp.mem_support_iff.mp hn))

/-- **The kernel of the cocycle is the Möbius subalgebra** `span {L₋₁, L₀, L₁}`. -/
theorem ker_wittCocycle :
    LinearMap.ker wittCocycle = Submodule.span ℝ {L (-1), L 0, L 1} := by
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    refine mem_of_modes _ x fun n hn ↦ Submodule.subset_span ?_
    have h1 := wittCocycle_neg_mode x n
    rw [hx, LinearMap.zero_apply] at h1
    have h2 := (mul_eq_zero.mp h1.symm).resolve_left hn
    have h3 : wittCocycle (L n) = 0 := by
      refine linear_ext_L fun k ↦ ?_
      rw [cocycle_L, h2, ite_self, LinearMap.zero_apply]
    rcases (wittCocycle_L_eq_zero_iff n).mp h3 with rfl | rfl | rfl <;> simp
  · rw [Submodule.span_le]
    rintro x (rfl | rfl | rfl)
    · exact (wittCocycle_L_eq_zero_iff _).mpr (by simp)
    · exact (wittCocycle_L_eq_zero_iff _).mpr (by simp)
    · exact (wittCocycle_L_eq_zero_iff _).mpr (by simp)

/-! ## The integral formula -/

/-- The vector field on the circle of an element of the Witt algebra, as its complex coefficient
function: `L_n ↦ i e^{inθ}`, which is `-t^(n+1) d/dt` for `t = e^{iθ}`. -/
def wittField : WittAlgebra →ₗ[ℝ] (ℝ → ℂ) :=
  (Finsupp.lift (ℝ → ℂ) ℝ ℤ fun (n : ℤ) (θ : ℝ) ↦
    Complex.I * Complex.exp (n * θ * Complex.I) : (ℤ →₀ ℝ) →ₗ[ℝ] (ℝ → ℂ))

/-- The vector field of the mode `L_n` is `i e^{inθ}`. -/
theorem wittField_L (n : ℤ) :
    wittField (L n) = fun θ : ℝ ↦ Complex.I * Complex.exp (n * θ * Complex.I) := by
  change (Finsupp.lift (ℝ → ℂ) ℝ ℤ _) (Finsupp.single n 1) = _
  rw [Finsupp.lift_apply, Finsupp.sum_single_index (by simp), one_smul]

private theorem contDiff_mode (c : ℂ) (n : ℤ) :
    ContDiff ℝ 3 fun θ : ℝ ↦ c * Complex.exp (n * θ * Complex.I) :=
  contDiff_const.mul (((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp)

private theorem deriv_mode (c : ℂ) (n : ℤ) :
    deriv (fun θ : ℝ ↦ c * Complex.exp (n * θ * Complex.I)) =
      fun θ : ℝ ↦ c * (n * Complex.I) * Complex.exp (n * θ * Complex.I) := by
  funext θ
  have h : HasDerivAt (fun θ : ℝ ↦ (n : ℂ) * (θ : ℂ) * Complex.I) ((n : ℂ) * 1 * Complex.I) θ :=
    ((hasDerivAt_id θ).ofReal_comp.const_mul (n : ℂ)).mul_const Complex.I
  rw [(h.cexp.const_mul c).deriv]
  ring

/-- The operator `f''' + f'`. -/
private def thirdOp (f : ℝ → ℂ) (θ : ℝ) : ℂ := iteratedDeriv 3 f θ + deriv f θ

private theorem thirdOp_mode (c : ℂ) (n : ℤ) (θ : ℝ) :
    thirdOp (fun θ : ℝ ↦ c * Complex.exp (n * θ * Complex.I)) θ =
      -(c * Complex.I * ((n : ℂ) ^ 3 - n)) * Complex.exp (n * θ * Complex.I) := by
  rw [thirdOp, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
    deriv_mode, deriv_mode, deriv_mode]
  linear_combination c * (n : ℂ) ^ 3 * Complex.I * Complex.exp (n * θ * Complex.I) * Complex.I_sq

private theorem contDiff_wittField (x : WittAlgebra) : ContDiff ℝ 3 (wittField x) := by
  induction x using mode_induction with
  | h0 => rw [map_zero]; exact contDiff_const
  | hadd x y hx hy => rw [map_add]; exact hx.add hy
  | hL a n => rw [map_smul, wittField_L]; exact contDiff_const.smul (contDiff_mode _ n)

private theorem thirdOp_add {f g : ℝ → ℂ} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (θ : ℝ) :
    thirdOp (f + g) θ = thirdOp f θ + thirdOp g θ := by
  rw [thirdOp, iteratedDeriv_add hf.contDiffAt hg.contDiffAt,
    deriv_add (hf.differentiable (by norm_num) θ) (hg.differentiable (by norm_num) θ), thirdOp,
    thirdOp]
  ring

private theorem thirdOp_smul {f : ℝ → ℂ} (hf : ContDiff ℝ 3 f) (a : ℝ) (θ : ℝ) :
    thirdOp (a • f) θ = a * thirdOp f θ := by
  rw [thirdOp, iteratedDeriv_const_smul hf.contDiffAt,
    deriv_const_smul _ (hf.differentiable (by norm_num) θ), thirdOp, Complex.real_smul,
    Complex.real_smul]
  ring

private theorem continuous_thirdOp {f : ℝ → ℂ} (hf : ContDiff ℝ 3 f) : Continuous (thirdOp f) :=
  (hf.continuous_iteratedDeriv 3 le_rfl).add (hf.continuous_deriv (by norm_num))

/-- The vector field of a bracket is the bracket `f g' - f' g` of the vector fields. This fixes the
factor `i` in `wittField`. -/
theorem wittField_lie (x y : WittAlgebra) (θ : ℝ) :
    wittField ⁅x, y⁆ θ =
      wittField x θ * deriv (wittField y) θ - deriv (wittField x) θ * wittField y θ := by
  have hd (x : WittAlgebra) : DifferentiableAt ℝ (wittField x) θ :=
    (contDiff_wittField x).differentiable (by norm_num) θ
  induction x using mode_induction with
  | h0 => simp
  | hadd x z hx hz =>
    rw [add_lie, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hz, deriv_add (hd x) (hd z)]
    ring
  | hL a m =>
    induction y using mode_induction with
    | h0 => simp
    | hadd y z hy hz =>
      rw [lie_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hy, hz, deriv_add (hd y) (hd z)]
      ring
    | hL b n =>
      rw [smul_lie, lie_smul, map_smul, map_smul, map_smul, map_smul, deriv_const_smul _ (hd _),
        deriv_const_smul _ (hd _), lie_L, map_smul, wittField_L, wittField_L, wittField_L,
        deriv_mode, deriv_mode]
      simp only [Pi.smul_apply, Complex.real_smul]
      have h : Complex.exp (((m + n : ℤ) : ℂ) * θ * Complex.I) =
          Complex.exp (m * θ * Complex.I) * Complex.exp (n * θ * Complex.I) := by
        rw [← Complex.exp_add]; push_cast; ring_nf
      rw [h]
      push_cast
      linear_combination (a * b * ((m : ℂ) - n) * Complex.I * Complex.exp (m * θ * Complex.I) *
        Complex.exp (n * θ * Complex.I)) * Complex.I_sq

private theorem integral_mode (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (k * θ * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp
  · have hk : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have h1 (θ : ℝ) : Complex.exp (k * θ * Complex.I) = Complex.exp (k * Complex.I * θ) := by
      ring_nf
    simp_rw [h1]
    rw [integral_exp_mul_complex hk]
    have h2 : (k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) = k * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [h2, Complex.exp_int_mul_two_pi_mul_I]
    simp

private theorem integral_modes (c d : ℂ) (m n : ℤ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, thirdOp (fun θ : ℝ ↦ c * Complex.exp (m * θ * Complex.I)) θ *
        (d * Complex.exp (n * θ * Complex.I)) =
      -(c * d * Complex.I * ((m : ℂ) ^ 3 - m)) * if m + n = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [← integral_mode, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have h : Complex.exp (((m + n : ℤ) : ℂ) * θ * Complex.I) =
      Complex.exp (m * θ * Complex.I) * Complex.exp (n * θ * Complex.I) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  simp only [thirdOp_mode, h]
  ring

/-- **The integral formula for the Virasoro cocycle.** For vector fields `f = wittField x` and
`g = wittField y` on the circle, `c(x, y) = 1/12 · 1/(2πi) · ∮ (f''' + f') g dθ`. -/
theorem wittCocycle_eq_integral (x y : WittAlgebra) :
    (wittCocycle x y : ℂ) = 1 / 12 * (1 / (2 * Real.pi * Complex.I)) *
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        (iteratedDeriv 3 (wittField x) θ + deriv (wittField x) θ) * wittField y θ := by
  change _ = _ * ∫ θ in (0 : ℝ)..2 * Real.pi, thirdOp (wittField x) θ * wittField y θ
  have hi (x y : WittAlgebra) : IntervalIntegrable
      (fun θ ↦ thirdOp (wittField x) θ * wittField y θ) MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_thirdOp (contDiff_wittField x)).mul
      (contDiff_wittField y).continuous).intervalIntegrable _ _
  induction x using mode_induction with
  | h0 =>
    have : thirdOp (0 : ℝ → ℂ) = 0 := by
      funext θ
      change thirdOp (fun _ ↦ 0) θ = 0
      simpa using thirdOp_mode 0 0 θ
    simp [this]
  | hadd x z hx hz =>
    have h (θ : ℝ) : thirdOp (wittField (x + z)) θ * wittField y θ =
        thirdOp (wittField x) θ * wittField y θ + thirdOp (wittField z) θ * wittField y θ := by
      rw [map_add, thirdOp_add (contDiff_wittField x) (contDiff_wittField z), add_mul]
    simp_rw [h]
    rw [intervalIntegral.integral_add (hi x y) (hi z y), map_add, LinearMap.add_apply,
      Complex.ofReal_add, hx, hz]
    ring
  | hL a m =>
    induction y using mode_induction with
    | h0 => simp
    | hadd y z hy hz =>
      have h (θ : ℝ) : thirdOp (wittField (a • L m)) θ * wittField (y + z) θ =
          thirdOp (wittField (a • L m)) θ * wittField y θ +
            thirdOp (wittField (a • L m)) θ * wittField z θ := by
        rw [map_add, Pi.add_apply, mul_add]
      simp_rw [h]
      rw [intervalIntegral.integral_add (hi _ y) (hi _ z), map_add, Complex.ofReal_add, hy, hz]
      ring
    | hL b n =>
      have h (θ : ℝ) : thirdOp (wittField (a • L m)) θ * wittField (b • L n) θ =
          (a * b : ℂ) * (thirdOp (fun θ : ℝ ↦ Complex.I * Complex.exp (m * θ * Complex.I)) θ *
            (Complex.I * Complex.exp (n * θ * Complex.I))) := by
        rw [map_smul, thirdOp_smul (contDiff_wittField _), map_smul, Pi.smul_apply,
          Complex.real_smul, wittField_L, wittField_L]
        ring
      simp_rw [h]
      rw [intervalIntegral.integral_const_mul, integral_modes, map_smul, map_smul,
        LinearMap.smul_apply, cocycle_L]
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hI := Complex.I_ne_zero
      split_ifs
      · push_cast [smul_eq_mul]
        field_simp
        linear_combination (a * b * ((m : ℂ) ^ 3 - m)) * Complex.I_sq
      · simp

/-- **The same formula on the bare modes** `e^{imθ}`, which are not the vector fields of `L_m`. The
prefactor is then `+i/(2π)`. -/
theorem cocycle_L_eq_integral_modes (m n : ℤ) :
    (wittCocycle (L m) (L n) : ℂ) = 1 / 12 * (Complex.I / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        (iteratedDeriv 3 (fun θ : ℝ ↦ Complex.exp (m * θ * Complex.I)) θ +
          deriv (fun θ : ℝ ↦ Complex.exp (m * θ * Complex.I)) θ) *
            Complex.exp (n * θ * Complex.I) := by
  have h := integral_modes 1 1 m n
  simp only [one_mul] at h
  change _ = _ * ∫ θ in (0 : ℝ)..2 * Real.pi,
    thirdOp (fun θ : ℝ ↦ Complex.exp (m * θ * Complex.I)) θ * Complex.exp (n * θ * Complex.I)
  rw [h, cocycle_L]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  split_ifs
  · push_cast
    field_simp
    linear_combination ((m : ℂ) ^ 3 - m) * Complex.I_sq
  · simp

/-! ## The mixed cocycle of the BMS₃-type algebra -/

/-- The Virasoro cocycle with a supertranslation in the second slot. -/
private def superCocycle : WittAlgebra →ₗ[ℝ] SuperTrans →ₗ[ℝ] ℝ := wittCocycleAux

/-- The form `((X, α), (Y, β)) ↦ c(X, β) - c(Y, α)` on `BMSAlgebra`, where `c` is the Virasoro
cocycle. On generators it is `(L_m, T_n) ↦ δ_{m+n,0} (m³ - m)/12` and zero on `(L_m, L_n)` and
`(T_m, T_n)`. -/
def bmsMixedCocycle : BMSAlgebra →ₗ[ℝ] BMSAlgebra →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y ↦ superCocycle x.1 y.2 - superCocycle y.1 x.2)
    (fun x y z ↦ by
      simp only [BMSAlgebra.fst_add, BMSAlgebra.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun a x y ↦ by
      simp only [BMSAlgebra.fst_smul, BMSAlgebra.snd_smul, map_smul, LinearMap.smul_apply,
        smul_eq_mul]
      ring)
    (fun x y z ↦ by
      simp only [BMSAlgebra.fst_add, BMSAlgebra.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun a x y ↦ by
      simp only [BMSAlgebra.fst_smul, BMSAlgebra.snd_smul, map_smul, LinearMap.smul_apply,
        smul_eq_mul]
      ring)

private theorem bmsMixedCocycle_apply (x y : BMSAlgebra) :
    bmsMixedCocycle x y = superCocycle x.1 y.2 - superCocycle y.1 x.2 := rfl

/-- The value of the mixed cocycle on a superrotation and a supertranslation mode. -/
theorem bmsMixedCocycle_L_T (m n : ℤ) :
    bmsMixedCocycle (BMSAlgebra.bmsL m) (BMSAlgebra.bmsT n) =
      if m + n = 0 then ((m : ℝ) ^ 3 - m) / 12 else 0 := by
  rw [bmsMixedCocycle_apply]
  change wittCocycle (L m) (L n) - superCocycle 0 0 = _
  rw [map_zero, sub_zero, cocycle_L]

/-- The mixed cocycle is alternating. -/
theorem bmsMixedCocycle_self (x : BMSAlgebra) : bmsMixedCocycle x x = 0 := sub_self _

/-- **The mixed form is a 2-cocycle** of the BMS₃-type algebra. -/
theorem bmsMixedCocycle_isCocycle (x y z : BMSAlgebra) :
    bmsMixedCocycle x ⁅y, z⁆ = bmsMixedCocycle ⁅x, y⁆ z + bmsMixedCocycle y ⁅x, z⁆ := by
  have h (X Y : WittAlgebra) (t : SuperTrans) : superCocycle X (superAction Y t) =
      superCocycle (wittMul X Y) t + superCocycle Y (superAction X t) :=
    wittCocycle_cocycle_mem X Y t
  simp only [bmsMixedCocycle_apply, BMSAlgebra.bracket_fst, BMSAlgebra.bracket_snd, map_sub]
  linear_combination h x.1 y.1 z.2 - h x.1 z.1 y.2 + h y.1 z.1 x.2

/-- **The mixed cocycle is not a coboundary.** -/
theorem bmsMixedCocycle_not_coboundary :
    ¬ ∃ φ : BMSAlgebra →ₗ[ℝ] ℝ, ∀ x y, bmsMixedCocycle x y = φ ⁅x, y⁆ := by
  rintro ⟨φ, h⟩
  have h1 := h (BMSAlgebra.bmsL 1) (BMSAlgebra.bmsT (-1))
  have h2 := h (BMSAlgebra.bmsL 2) (BMSAlgebra.bmsT (-2))
  rw [bmsMixedCocycle_L_T, BMSAlgebra.bmsL_bmsT, map_smul] at h1 h2
  norm_num at h1 h2
  rw [h1] at h2
  norm_num at h2

end SKEFTHawking.Carrollian
