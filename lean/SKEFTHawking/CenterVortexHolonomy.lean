import Mathlib

/-!
# Holonomy of a fractional vortex as a centre element

A colour-flavour locked condensate is an `N × N` complex matrix `Φ` on which the gauge group SU(N)
acts from the left and the global U(1) acts by a phase. Around a vortex the condensate returns to
itself after a U(1) rotation by an angle `α` and parallel transport with holonomy `h ∈ SU(N)`:

    e^{iα} h Φ₀ = Φ₀.

This file contains the finite matrix statements that follow.

* If `Φ₀` is invertible, then `h = e^{-iα} 1`, so `h` is in the centre of SU(N) and
  `α ∈ (2π/N) ℤ` (`holonomy_eq_scalar`, `holonomy_mem_center`, `holonomy_phase_iff`).
* Every centre element occurs: with `T = diag(1 - 1/N, -1/N, ..., -1/N)` the centre of SU(N)
  consists of the matrices `exp(2πi k T) = e^{-2πi k/N} 1` (`exp_two_pi_vortexGenerator`,
  `mem_center_iff_exists_exp_vortexGenerator`). The condensate of the minimal vortex,
  `e^{iθ/N} exp(iθ T) = diag(e^{iθ}, 1, ..., 1)`, is single valued (`vortexCondensate_eq`,
  `vortexCondensate_periodic`).
* If `Φ₀` is not invertible, then every angle `α` is possible (`isUnit_iff_phase_quantized`);
  an explicit example for SU(3) is `partialHolonomy`.

These are standard facts. Vortices with fractional U(1) winding in the colour-flavour locked phase
were described by Balachandran, Digal and Matsuura (Phys. Rev. D 73, 074009, 2006).
-/

noncomputable section

namespace SKEFTHawking.CenterVortexHolonomy

open Matrix Complex
open scoped Real

variable {N : ℕ}

/-! ## Phases -/

private theorem star_phase_mul (x : ℝ) : star (cexp (x * I)) * cexp (x * I) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp

private theorem phase_mul_star (x : ℝ) : cexp (x * I) * star (cexp (x * I)) = 1 := by
  rw [mul_comm, star_phase_mul]

private theorem phase_neg_mul (x : ℝ) : cexp (x * I) * cexp (-(x * I)) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-! ## The holonomy for an invertible condensate -/

/-- **The holonomy is a scalar.** If `e^{iα} h Φ₀ = Φ₀` and `Φ₀` is invertible, then
`h = e^{-iα} 1`. -/
theorem holonomy_eq_scalar {Φ h : Matrix (Fin N) (Fin N) ℂ} {α : ℝ} (hΦ : IsUnit Φ)
    (heq : cexp (α * I) • (h * Φ) = Φ) : h = cexp (-(α * I)) • 1 := by
  have h1 : cexp (α * I) • h = 1 := by
    refine hΦ.mul_right_cancel ?_
    rw [Matrix.smul_mul, heq, one_mul]
  rw [← h1, smul_smul, mul_comm, phase_neg_mul, one_smul]

/-- The phase is an `N`-th root of unity: `e^{iNα} = 1`. -/
theorem holonomy_phase_pow {Φ h : Matrix (Fin N) (Fin N) ℂ} {α : ℝ} (hΦ : IsUnit Φ)
    (hdet : h.det = 1) (heq : cexp (α * I) • (h * Φ) = Φ) : cexp (α * I) ^ N = 1 := by
  rw [holonomy_eq_scalar hΦ heq, det_smul, det_one, mul_one, Fintype.card_fin] at hdet
  calc cexp (α * I) ^ N = (cexp (α * I) * cexp (-(α * I))) ^ N := by rw [mul_pow, hdet, mul_one]
    _ = 1 := by rw [phase_neg_mul, one_pow]

/-- **The holonomy is in the centre of SU(N).** -/
theorem holonomy_mem_center {Φ : Matrix (Fin N) (Fin N) ℂ} {h : specialUnitaryGroup (Fin N) ℂ}
    {α : ℝ} (hΦ : IsUnit Φ) (heq : cexp (α * I) • (h.val * Φ) = Φ) :
    h ∈ Subgroup.center (specialUnitaryGroup (Fin N) ℂ) :=
  Subgroup.mem_center_iff.mpr fun g => Subtype.ext (by
    change g.val * h.val = h.val * g.val
    rw [holonomy_eq_scalar hΦ heq]
    simp)

/-! ## The minimal vortex -/

/-- The generator `T = diag(1 - 1/N, -1/N, ..., -1/N)` of the gauge rotation that accompanies the
minimal vortex. -/
def vortexGenerator (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  diagonal fun i => (if i.val = 0 then 1 else 0) - 1 / (N : ℂ)

/-- The generator is traceless. -/
theorem trace_vortexGenerator [NeZero N] : (vortexGenerator N).trace = 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h0 : ∀ i : Fin N, (i.val = 0) = (i = 0) := fun i => propext Fin.val_eq_zero_iff
  simp only [vortexGenerator, trace_diagonal, Finset.sum_sub_distrib, h0]
  simp [hN]

/-- The one-parameter group of the generator in components. -/
theorem exp_smul_vortexGenerator (N : ℕ) (θ : ℝ) :
    NormedSpace.exp ((θ * I) • vortexGenerator N) =
      diagonal fun i => cexp (θ * I * ((if i.val = 0 then 1 else 0) - 1 / (N : ℂ))) := by
  rw [vortexGenerator, ← diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  rfl

/-- **The holonomy of `k` minimal vortices:** `exp(2πi k T) = e^{-2πi k/N} 1`. -/
theorem exp_two_pi_vortexGenerator (N : ℕ) (k : ℤ) :
    NormedSpace.exp (((2 * π * k : ℝ) * I) • vortexGenerator N) =
      cexp (-((2 * π * k / N : ℝ) * I)) • 1 := by
  rw [exp_smul_vortexGenerator, smul_one_eq_diagonal]
  congr 1
  funext i
  split_ifs with hi
  · rw [show (2 * π * k : ℝ) * I * (1 - 1 / (N : ℂ)) =
      -((2 * π * k / N : ℝ) * I) + k * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · congr 1
    push_cast
    ring

/-- A scalar matrix `ζ 1` with `|ζ| = 1` and `ζ^N = 1` is in SU(N). -/
private theorem scalar_mem {ζ : ℂ} (h1 : ζ * star ζ = 1) (h2 : ζ ^ N = 1) :
    ζ • (1 : Matrix (Fin N) (Fin N) ℂ) ∈ specialUnitaryGroup (Fin N) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [star_smul, star_one, smul_mul_smul_comm, one_mul, h1, one_smul]
  · rw [det_smul, det_one, mul_one, Fintype.card_fin, h2]

/-- The matrices `exp(2πi k T)` have determinant one and are unitary. -/
theorem exp_two_pi_vortexGenerator_mem [NeZero N] (k : ℤ) :
    NormedSpace.exp (((2 * π * k : ℝ) * I) • vortexGenerator N) ∈
      specialUnitaryGroup (Fin N) ℂ := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [exp_two_pi_vortexGenerator]
  refine scalar_mem ?_ ?_
  · simpa using phase_mul_star (-(2 * π * k / N))
  · rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
    refine ⟨-k, ?_⟩
    push_cast
    field_simp

/-- **Quantization of the angle.** For an invertible condensate the condition
`e^{iα} h Φ₀ = Φ₀` has a solution `h ∈ SU(N)` exactly if `α ∈ (2π/N) ℤ`. -/
theorem holonomy_phase_iff [NeZero N] {Φ : Matrix (Fin N) (Fin N) ℂ} (hΦ : IsUnit Φ) (α : ℝ) :
    (∃ h ∈ specialUnitaryGroup (Fin N) ℂ, cexp (α * I) • (h * Φ) = Φ) ↔
      ∃ k : ℤ, α = 2 * π / N * k := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  constructor
  · rintro ⟨h, hh, heq⟩
    have h1 := holonomy_phase_pow hΦ (mem_specialUnitaryGroup_iff.mp hh).2 heq
    rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    refine ⟨k, ?_⟩
    have h2 : (N : ℂ) * α = k * (2 * π) := by
      refine mul_right_cancel₀ Complex.I_ne_zero ?_
      linear_combination hk
    have h3 : (N : ℝ) * α = k * (2 * π) := by exact_mod_cast h2
    field_simp
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨_, exp_two_pi_vortexGenerator_mem k, ?_⟩
    rw [exp_two_pi_vortexGenerator, Matrix.smul_mul, one_mul, smul_smul,
      show 2 * π / N * k = 2 * π * k / N by ring, phase_neg_mul, one_smul]

/-! ## The centre of SU(N) -/

/-- An element of the centre of SU(N) commutes with every matrix, because the unitary matrices span
all matrices and every unitary matrix is a phase times an element of SU(N). -/
private theorem commute_of_mem_center [NeZero N] {z : specialUnitaryGroup (Fin N) ℂ}
    (hz : z ∈ Subgroup.center (specialUnitaryGroup (Fin N) ℂ)) (A : Matrix (Fin N) (Fin N) ℂ) :
    A * z.val = z.val * A := by
  have hspan : Submodule.span ℂ
      (SetLike.coe (unitary (Matrix (Fin N) (Fin N) ℂ))) = ⊤ := by
    open scoped Matrix.Norms.L2Operator in
    exact CStarAlgebra.span_unitary (Matrix (Fin N) (Fin N) ℂ)
  have hA : A ∈ Submodule.span ℂ (SetLike.coe (unitary (Matrix (Fin N) (Fin N) ℂ))) := by
    rw [hspan]
    trivial
  induction hA using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq u.det (NeZero.pos N)
    have hd : star u.det * u.det = 1 := (det_of_mem_unitary hu).1
    have hω1 : ω * star ω = 1 := by
      have h1 : Complex.normSq u.det = 1 := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self] at hd
        exact_mod_cast hd
      rw [← hω, map_pow] at h1
      have h2 : Complex.normSq ω = 1 :=
        (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg ω) (NeZero.ne N)).mp h1
      rw [Complex.star_def, Complex.mul_conj, h2, Complex.ofReal_one]
    have hmem : star ω • u ∈ specialUnitaryGroup (Fin N) ℂ := by
      rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [star_smul, star_star, smul_mul_smul_comm, mul_comm, hω1, one_smul]
        exact hu.2
      · rw [det_smul, Fintype.card_fin, ← hω, ← mul_pow, mul_comm, hω1, one_pow]
    have hc := congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨_, hmem⟩)
    change (star ω • u) * z.val = z.val * (star ω • u) at hc
    have hc' := congrArg (fun M => ω • M) hc
    simpa only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hω1, one_smul] using hc'
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | smul c a _ ha => rw [Matrix.smul_mul, Matrix.mul_smul, ha]

/-- **The centre of SU(N) consists of the holonomies of `k` minimal vortices.** -/
theorem mem_center_iff_exists_exp_vortexGenerator [NeZero N]
    (z : specialUnitaryGroup (Fin N) ℂ) :
    z ∈ Subgroup.center (specialUnitaryGroup (Fin N) ℂ) ↔
      ∃ k : ℤ, z.val = NormedSpace.exp (((2 * π * k : ℝ) * I) • vortexGenerator N) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  constructor
  · intro hz
    have hr : z.val ∈ Set.range (scalar (Fin N)) :=
      mem_range_scalar_iff_commute_single'.mpr fun i j => commute_of_mem_center hz _
    obtain ⟨ζ, hζ⟩ := hr
    have hζ' : z.val = ζ • 1 := by
      rw [← hζ, scalar_apply, smul_one_eq_diagonal]
    have hdet := (mem_specialUnitaryGroup_iff.mp z.2).2
    rw [hζ', det_smul, det_one, mul_one, Fintype.card_fin] at hdet
    have hζ0 : ζ ≠ 0 := by
      rintro rfl
      simp [NeZero.ne N] at hdet
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (N : ℂ) * Complex.log ζ = k * (2 * π * I) := by
      rw [← Complex.exp_eq_one_iff, Complex.exp_natCast_mul, Complex.exp_log hζ0, hdet]
    refine ⟨-k, ?_⟩
    rw [hζ', exp_two_pi_vortexGenerator]
    congr 1
    rw [← Complex.exp_log hζ0]
    congr 1
    refine mul_left_cancel₀ hN ?_
    rw [hk]
    push_cast
    field_simp
  · rintro ⟨k, hk⟩
    refine holonomy_mem_center (Φ := 1) (α := 2 * π * k / N) isUnit_one ?_
    rw [hk, exp_two_pi_vortexGenerator, mul_one, smul_smul, phase_neg_mul, one_smul]

/-! ## The condensate of the minimal vortex -/

/-- The condensate of the minimal vortex at polar angle `θ`: the vacuum `1` rotated by the phase
`e^{iθ/N}` and the gauge transformation `exp(iθ T)`. -/
def vortexCondensate (N : ℕ) (θ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  cexp ((θ / N : ℝ) * I) • NormedSpace.exp ((θ * I) • vortexGenerator N)

/-- In components the condensate is `diag(e^{iθ}, 1, ..., 1)`. -/
theorem vortexCondensate_eq (N : ℕ) (θ : ℝ) :
    vortexCondensate N θ = diagonal fun i => if i.val = 0 then cexp (θ * I) else 1 := by
  rw [vortexCondensate, exp_smul_vortexGenerator, ← diagonal_smul]
  congr 1
  funext i
  rw [Pi.smul_apply, smul_eq_mul, ← Complex.exp_add]
  split_ifs
  · congr 1
    push_cast
    ring
  · have h : ((θ / N : ℝ) : ℂ) * I + θ * I * (0 - 1 / (N : ℂ)) = 0 := by
      push_cast
      ring
    rw [h, Complex.exp_zero]

/-- **The condensate of the minimal vortex is single valued,** although its two factors are not:
for `N ≥ 2` each changes by a nontrivial `N`-th root of unity around the vortex. -/
theorem vortexCondensate_periodic (N : ℕ) :
    Function.Periodic (vortexCondensate N) (2 * π) := by
  intro θ
  have h : cexp ((θ + 2 * π : ℝ) * I) = cexp (θ * I) := by
    rw [show ((θ + 2 * π : ℝ) : ℂ) * I = θ * I + 2 * π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [vortexCondensate_eq, vortexCondensate_eq, h]

/-! ## Condensates that are not invertible -/

/-- **Without invertibility every angle is possible.** If `Φ₀` is not invertible, then for every
`α` there is an `h ∈ SU(N)` with `e^{iα} h Φ₀ = Φ₀`. The holonomy multiplies a direction that is
orthogonal to the range of `Φ₀` by `e^{i(N-1)α}`. -/
theorem exists_holonomy_of_not_isUnit {Φ : Matrix (Fin N) (Fin N) ℂ} (hΦ : ¬ IsUnit Φ) (α : ℝ) :
    ∃ h ∈ specialUnitaryGroup (Fin N) ℂ, cexp (α * I) • (h * Φ) = Φ := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hΦ
  obtain ⟨w, hw, hwΦ⟩ := exists_vecMul_eq_zero_iff.mpr hΦ
  have hs : w ⬝ᵥ star w ≠ 0 := by
    open scoped ComplexOrder in
    exact fun h => hw (dotProduct_self_star_eq_zero.mp h)
  have hsreal : star (w ⬝ᵥ star w) = w ⬝ᵥ star w := by
    rw [← star_dotProduct_star, star_star]
  set s := w ⬝ᵥ star w
  set P : Matrix (Fin N) (Fin N) ℂ := s⁻¹ • vecMulVec (star w) w with hP
  have hPΦ : P * Φ = 0 := by
    rw [hP, Matrix.smul_mul, vecMulVec_mul, hwΦ]
    simp
  have hPP : P * P = P := by
    rw [hP, smul_mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul]
    congr 1
    change s⁻¹ * s⁻¹ * s = s⁻¹
    field_simp
  have hPstar : star P = P := by
    rw [hP, star_smul, star_inv₀, hsreal, star_eq_conjTranspose, conjTranspose_vecMulVec,
      star_star]
  set c : ℂ := cexp ((N * α : ℝ) * I) with hc
  have hcc : c * star c = 1 := phase_mul_star _
  have hdet : (1 + (c - 1) • P).det = c := by
    have h1 : (c - 1) • P = vecMulVec (((c - 1) * s⁻¹) • star w) w := by
      rw [hP, smul_smul, smul_vecMulVec]
    rw [h1, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul,
      smul_eq_mul]
    change 1 + (c - 1) * s⁻¹ * s = c
    field_simp
    ring
  have hunit : (1 + (c - 1) • P) * star (1 + (c - 1) • P) = 1 := by
    rw [star_add, star_one, star_smul, hPstar, star_sub, star_one, add_mul, one_mul, mul_add,
      mul_one, smul_mul_smul_comm, hPP, add_assoc, ← add_smul, ← add_smul]
    have h0 : star c - 1 + ((c - 1) + (c - 1) * (star c - 1)) = 0 := by
      linear_combination hcc
    rw [h0, zero_smul, add_zero]
  refine ⟨cexp (-(α * I)) • (1 + (c - 1) • P), ?_, ?_⟩
  · rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [star_smul, smul_mul_smul_comm, hunit]
      have h1 := phase_mul_star (-α)
      rw [Complex.ofReal_neg, neg_mul] at h1
      rw [h1, one_smul]
    · rw [det_smul, hdet, Fintype.card_fin, ← Complex.exp_natCast_mul, hc, ← Complex.exp_add,
        ← Complex.exp_zero]
      congr 1
      push_cast
      ring
  · rw [Matrix.smul_mul, smul_smul, phase_neg_mul, one_smul, add_mul, one_mul, Matrix.smul_mul,
      hPΦ, smul_zero, add_zero]

/-- **Invertibility is the exact condition.** The angles are restricted to `(2π/N) ℤ` if and only
if `Φ₀` is invertible. -/
theorem isUnit_iff_phase_quantized [NeZero N] (Φ : Matrix (Fin N) (Fin N) ℂ) :
    IsUnit Φ ↔ ∀ α : ℝ, (∃ h ∈ specialUnitaryGroup (Fin N) ℂ, cexp (α * I) • (h * Φ) = Φ) →
      ∃ k : ℤ, α = 2 * π / N * k := by
  refine ⟨fun hΦ α => (holonomy_phase_iff hΦ α).mp, fun H => ?_⟩
  by_contra hΦ
  obtain ⟨k, hk⟩ := H (π / N) (exists_holonomy_of_not_isUnit hΦ _)
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h1 : (1 : ℝ) = 2 * k := by
    field_simp at hk
    linarith
  have h2 : (1 : ℤ) = 2 * k := by exact_mod_cast h1
  omega

/-! ### An explicit example for SU(3) -/

/-- The element `diag(e^{-iα}, e^{-iα}, e^{2iα})` of SU(3). -/
def partialHolonomy (α : ℝ) : specialUnitaryGroup (Fin 3) ℂ :=
  ⟨diagonal ![cexp ((-α : ℝ) * I), cexp ((-α : ℝ) * I), cexp ((2 * α : ℝ) * I)], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      fin_cases i
      · exact phase_mul_star _
      · exact phase_mul_star _
      · exact phase_mul_star _
    · rw [det_diagonal, Fin.prod_univ_three]
      change cexp _ * cexp _ * cexp _ = 1
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      push_cast
      ring⟩

/-- A condensate `diag(a, b, 0)` with `a, b ≠ 0` has rank two. -/
theorem rank_diagonal_two {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (diagonal ![a, b, 0]).rank = 2 := by
  classical
  rw [rank_diagonal, Fintype.card_subtype,
    show (Finset.univ.filter fun i : Fin 3 => ![a, b, 0] i ≠ 0) = {0, 1} by
      ext i
      fin_cases i <;> simp [ha, hb]]
  rfl

/-- The condensate `diag(a, b, 0)` returns to itself with `partialHolonomy α`, for every `α`. -/
theorem partialHolonomy_condition (a b : ℂ) (α : ℝ) :
    cexp (α * I) • ((partialHolonomy α).val * diagonal ![a, b, 0]) = diagonal ![a, b, 0] := by
  have h1 : cexp (α * I) * cexp ((-α : ℝ) * I) = 1 := by
    rw [Complex.ofReal_neg, neg_mul, phase_neg_mul]
  change cexp (α * I) • (diagonal _ * diagonal _) = _
  rw [diagonal_mul_diagonal, ← diagonal_smul]
  congr 1
  funext i
  fin_cases i
  · change cexp (α * I) * (cexp ((-α : ℝ) * I) * a) = a
    rw [← mul_assoc, h1, one_mul]
  · change cexp (α * I) * (cexp ((-α : ℝ) * I) * b) = b
    rw [← mul_assoc, h1, one_mul]
  · change cexp (α * I) * (cexp ((2 * α : ℝ) * I) * 0) = 0
    rw [mul_zero, mul_zero]

/-- **For rank two the centre is not forced:** `partialHolonomy α` is in the centre of SU(3) only if
`e^{3iα} = 1`. -/
theorem partialHolonomy_mem_center_iff (α : ℝ) :
    partialHolonomy α ∈ Subgroup.center (specialUnitaryGroup (Fin 3) ℂ) ↔
      cexp (α * I) ^ 3 = 1 := by
  have hpow : cexp ((2 * α : ℝ) * I) = cexp (α * I) ^ 3 * cexp ((-α : ℝ) * I) := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (mem_center_iff_exists_exp_vortexGenerator _).mp h
    rw [exp_two_pi_vortexGenerator, smul_one_eq_diagonal] at hk
    have h0 := congrFun (congrFun hk 0) 0
    have h2 := congrFun (congrFun hk 2) 2
    rw [diagonal_apply_eq] at h0 h2
    change cexp ((-α : ℝ) * I) = _ at h0
    change cexp ((2 * α : ℝ) * I) = _ at h2
    rw [← h0, hpow] at h2
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h2.trans (one_mul _).symm)
  · intro h
    rw [h, one_mul] at hpow
    have hs : (partialHolonomy α).val = cexp ((-α : ℝ) * I) • 1 := by
      change diagonal _ = _
      rw [smul_one_eq_diagonal, hpow]
      congr 1
      funext i
      fin_cases i <;> rfl
    refine Subgroup.mem_center_iff.mpr fun g => Subtype.ext ?_
    change g.val * (partialHolonomy α).val = (partialHolonomy α).val * g.val
    rw [hs]
    simp

/-- At `α = π` the holonomy `diag(-1, -1, 1)` is not in the centre of SU(3). -/
theorem partialHolonomy_pi_not_mem_center :
    partialHolonomy π ∉ Subgroup.center (specialUnitaryGroup (Fin 3) ℂ) := by
  rw [partialHolonomy_mem_center_iff, Complex.exp_pi_mul_I]
  norm_num

end SKEFTHawking.CenterVortexHolonomy
