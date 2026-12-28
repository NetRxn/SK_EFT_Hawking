import SKEFTHawking.Basic
import Physlib.Particles.FlavorPhysics.CKMMatrix.StandardParameterization.Basic
import Mathlib

/-!
# Mixing of light neutrinos

The mixing matrix `U` of three light neutrinos is a unitary `3 × 3` matrix. This file proves three
statements about it.

1. **Which phases are physical.** Multiplying the columns of `U` by phases redefines the neutrino
   fields. The matrix `U m² U†`, which governs oscillations, does not change (`massSq_rephase`). The
   Majorana mass matrix `U m Uᵀ` changes unless each phase is a sign or its mass is zero
   (`majoranaMass_rephase_iff`). So the column phases are unphysical for Dirac neutrinos and
   physical for Majorana neutrinos, whatever their values are. Vanishing phases do not make a
   neutrino a Dirac particle.
2. **Neutrinoless double beta decay.** The effective mass is `|∑ U_ei² m_i|`. As the phases vary, it
   takes exactly the values that a quadrilateral with sides `|U_ei|² m_i` allows
   (`exists_effectiveMass_iff`).
3. **Equal rows for the muon and the tau.** In the standard parametrization the two rows have equal
   magnitudes exactly when `θ₂₃ = π/4` and `sin θ₁₂ cos θ₁₂ sin θ₁₃ cos δ = 0`
   (`equalRows_standard_iff`).

The best fit of NuFit-6.0 for normal ordering has `θ₂₃ = 43.3°` and `δ = 212°` with the IceCube and
Super-Kamiokande atmospheric data, and `48.5°` and `177°` in the variant without the
Super-Kamiokande data. Neither has equal rows. No derivation of the angles is given here. The two
hypotheses in section 5 state the symmetry, exactly and up to a tolerance.

## References

- Esteban et al. (NuFit-6.0), JHEP 12 (2024) 216, arXiv:2410.05380.
- Mohapatra, Smirnov, Annu. Rev. Nucl. Part. Sci. 56, 569 (2006), arXiv:hep-ph/0603118.
- Harrison, Scott, Phys. Lett. B 547, 219 (2002), arXiv:hep-ph/0210197.
- The standard parametrization and its unitarity are from Physlib
  (`Physlib.Particles.FlavorPhysics.CKMMatrix`).
-/

noncomputable section

open Matrix

namespace SKEFTHawking.NeutrinoMixing

/-! ## 1. The mixing matrix -/

/-- The mixing matrix of three light neutrinos. Rows are the flavours `e, μ, τ` and columns the mass
    eigenstates. The structure is the same for Dirac and Majorana neutrinos. -/
structure PMNSMatrix where
  /-- The underlying 3×3 complex unitary matrix. -/
  toMatrix : Matrix (Fin 3) (Fin 3) ℂ
  /-- Membership in Mathlib's unitary submonoid. -/
  isUnitary : toMatrix ∈ Matrix.unitaryGroup (Fin 3) ℂ

/-- Element accessor mirroring HepLean's `[V]αβ`. -/
def get (V : PMNSMatrix) (α β : Fin 3) : ℂ := V.toMatrix α β

/-- Unitarity unfolds to `Uᴴ · U = 1`. Direct rewrite of the unitary-group
membership characterization, packaged for downstream consumers. -/
theorem star_mul_self_eq_one (V : PMNSMatrix) :
    star V.toMatrix * V.toMatrix = 1 := by
  rcases (Matrix.mem_unitaryGroup_iff'.mp V.isUnitary) with h
  exact h

/-- Companion identity: `U · Uᴴ = 1`. -/
theorem mul_star_self_eq_one (V : PMNSMatrix) :
    V.toMatrix * star V.toMatrix = 1 := by
  rcases (Matrix.mem_unitaryGroup_iff.mp V.isUnitary) with h
  exact h

/-! ## 2. The identity matrix -/

/-- The identity matrix, for neutrinos that do not mix. -/
def PMNSMatrix.identity : PMNSMatrix where
  toMatrix := 1
  isUnitary := Submonoid.one_mem _

instance : Inhabited PMNSMatrix := ⟨PMNSMatrix.identity⟩

/-- The diagonal entries of the identity matrix are 1. -/
@[simp] theorem identity_diagonal (α : Fin 3) :
    get PMNSMatrix.identity α α = 1 := by
  unfold get PMNSMatrix.identity
  simp

/-- Identity PMNS off-diagonal entries vanish. -/
theorem identity_offdiagonal {α β : Fin 3} (h : α ≠ β) :
    get PMNSMatrix.identity α β = 0 := by
  unfold get PMNSMatrix.identity
  simp [Matrix.one_apply_ne h]

/-! ## 3. Phases of the mass eigenstates -/

/-- The diagonal matrix of three phases. -/
def phaseMatrix (β : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal fun i => Complex.exp (β i * Complex.I)

theorem phaseMatrix_mul_star (β : Fin 3 → ℝ) : phaseMatrix β * star (phaseMatrix β) = 1 := by
  rw [phaseMatrix, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  funext i
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]

/-- Multiply column `i` by `exp(i β_i)`. This redefines the field of the mass eigenstate `i`. -/
def rephase (V : PMNSMatrix) (β : Fin 3 → ℝ) : PMNSMatrix where
  toMatrix := V.toMatrix * phaseMatrix β
  isUnitary := mul_mem V.isUnitary (mem_unitaryGroup_iff.2 (phaseMatrix_mul_star β))

theorem get_rephase (V : PMNSMatrix) (β : Fin 3 → ℝ) (a i : Fin 3) :
    get (rephase V β) a i = get V a i * Complex.exp (β i * Complex.I) := by
  simp [get, rephase, phaseMatrix, mul_diagonal]

/-- The magnitudes of the entries do not depend on the phases. -/
theorem norm_get_rephase (V : PMNSMatrix) (β : Fin 3 → ℝ) (a i : Fin 3) :
    ‖get (rephase V β) a i‖ = ‖get V a i‖ := by
  rw [get_rephase, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The matrix `U m² U†`. It is `M M†` for the neutrino mass matrix `M` in the flavour basis, and it
    governs oscillations. -/
def massSq (V : PMNSMatrix) (m : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  V.toMatrix * diagonal (fun i => (m i : ℂ) ^ 2) * star V.toMatrix

/-- **Oscillations do not see the column phases.** -/
theorem massSq_rephase (V : PMNSMatrix) (m : Fin 3 → ℝ) (β : Fin 3 → ℝ) :
    massSq (rephase V β) m = massSq V m := by
  have h : phaseMatrix β * diagonal (fun i => (m i : ℂ) ^ 2) * star (phaseMatrix β) =
      diagonal (fun i => (m i : ℂ) ^ 2) := by
    have hc : phaseMatrix β * diagonal (fun i => (m i : ℂ) ^ 2) =
        diagonal (fun i => (m i : ℂ) ^ 2) * phaseMatrix β := by
      simp only [phaseMatrix, diagonal_mul_diagonal, mul_comm]
    rw [hc, Matrix.mul_assoc, phaseMatrix_mul_star, Matrix.mul_one]
  calc massSq (rephase V β) m
      = V.toMatrix * (phaseMatrix β * diagonal (fun i => (m i : ℂ) ^ 2) * star (phaseMatrix β)) *
          star V.toMatrix := by
        simp only [massSq, rephase, star_mul, Matrix.mul_assoc]
    _ = massSq V m := by rw [h, massSq]

/-- The Majorana mass matrix `U m Uᵀ` in the flavour basis. -/
def majoranaMass (V : PMNSMatrix) (m : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  V.toMatrix * diagonal (fun i => (m i : ℂ)) * V.toMatrixᵀ

theorem majoranaMass_symm (V : PMNSMatrix) (m : Fin 3 → ℝ) :
    (majoranaMass V m)ᵀ = majoranaMass V m := by
  simp [majoranaMass, Matrix.mul_assoc]

/-- **The column phases of Majorana neutrinos are physical.** A change of the phases leaves the
    Majorana mass matrix unchanged only if `exp(2iβ) = 1` for every state with a mass. -/
theorem majoranaMass_rephase_iff (V : PMNSMatrix) (m : Fin 3 → ℝ) (β : Fin 3 → ℝ) :
    majoranaMass (rephase V β) m = majoranaMass V m ↔
      ∀ i, m i = 0 ∨ Complex.exp (β i * Complex.I) ^ 2 = 1 := by
  have hD : majoranaMass (rephase V β) m = V.toMatrix *
      diagonal (fun i => (m i : ℂ) * Complex.exp (β i * Complex.I) ^ 2) * V.toMatrixᵀ := by
    have : phaseMatrix β * diagonal (fun i => (m i : ℂ)) * phaseMatrix β =
        diagonal (fun i => (m i : ℂ) * Complex.exp (β i * Complex.I) ^ 2) := by
      simp only [phaseMatrix, diagonal_mul_diagonal]
      congr 1; funext i; ring
    rw [← this]
    simp only [majoranaMass, rephase, transpose_mul, Matrix.mul_assoc]
    simp [phaseMatrix]
  have hcancel : ∀ A B : Matrix (Fin 3) (Fin 3) ℂ,
      V.toMatrix * A * V.toMatrixᵀ = V.toMatrix * B * V.toMatrixᵀ ↔ A = B := by
    intro A B
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have ht : V.toMatrixᵀ * (star V.toMatrix)ᵀ = 1 := by
      rw [← transpose_mul, star_mul_self_eq_one, transpose_one]
    have e : ∀ X : Matrix (Fin 3) (Fin 3) ℂ,
        star V.toMatrix * (V.toMatrix * X * V.toMatrixᵀ) * (star V.toMatrix)ᵀ = X := fun X => by
      rw [Matrix.mul_assoc V.toMatrix X, ← Matrix.mul_assoc (star V.toMatrix),
        star_mul_self_eq_one, Matrix.one_mul, Matrix.mul_assoc, ht, Matrix.mul_one]
    rw [← e A, h, e B]
  rw [hD, majoranaMass, hcancel, diagonal_eq_diagonal_iff]
  refine forall_congr' fun i => ?_
  constructor
  · intro h
    rcases eq_or_ne (m i) 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) (by rw [h, mul_one]))
  · rintro (h | h) <;> simp [h]

/-! ## 4. The effective mass of neutrinoless double beta decay -/

/-- The effective Majorana mass, the size of the `ee` entry of the Majorana mass matrix. -/
def effectiveMass (V : PMNSMatrix) (m : Fin 3 → ℝ) : ℝ := ‖majoranaMass V m 0 0‖

theorem effectiveMass_eq (V : PMNSMatrix) (m : Fin 3 → ℝ) :
    effectiveMass V m = ‖∑ i, get V 0 i ^ 2 * (m i : ℂ)‖ := by
  rw [effectiveMass, majoranaMass, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, get]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Two sides of lengths `p` and `q` can be turned so that their sum has any length between
    `|p - q|` and `p + q`. -/
theorem exists_phase_norm_eq {p q s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h₁ : |p - q| ≤ s)
    (h₂ : s ≤ p + q) : ∃ φ : ℝ, ‖(p : ℂ) + q * Complex.exp (φ * Complex.I)‖ = s := by
  have hc : ContinuousOn (fun φ : ℝ => ‖(p : ℂ) + q * Complex.exp (φ * Complex.I)‖)
      (Set.Icc 0 Real.pi) := by fun_prop
  have h0 : ‖(p : ℂ) + q * Complex.exp ((0 : ℝ) * Complex.I)‖ = p + q := by
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (add_nonneg hp hq)]
  have hπ : ‖(p : ℂ) + q * Complex.exp ((Real.pi : ℝ) * Complex.I)‖ = |p - q| := by
    rw [Complex.exp_pi_mul_I, mul_neg_one, ← sub_eq_add_neg, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨φ, -, hφ⟩ := intermediate_value_Icc' Real.pi_pos.le hc
    (show s ∈ Set.Icc _ _ from ⟨hπ.trans_le h₁, h₂.trans_eq h0.symm⟩)
  exact ⟨φ, hφ⟩

/-- **Quadrilateral.** Three sides `a`, `b`, `c` can be turned so that their sum has length `t`
    exactly when no one of the four lengths is larger than the sum of the other three. -/
theorem exists_phases_norm_eq_iff {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 ≤ t) :
    (∃ α β γ : ℝ, ‖(a : ℂ) * Complex.exp (α * Complex.I) + b * Complex.exp (β * Complex.I) +
        c * Complex.exp (γ * Complex.I)‖ = t) ↔
      t ≤ a + b + c ∧ a ≤ t + b + c ∧ b ≤ t + a + c ∧ c ≤ t + a + b := by
  constructor
  · rintro ⟨α, β, γ, h⟩
    set A := (a : ℂ) * Complex.exp (α * Complex.I) with hA
    set B := (b : ℂ) * Complex.exp (β * Complex.I) with hB
    set C := (c : ℂ) * Complex.exp (γ * Complex.I) with hC
    have nA : ‖A‖ = a := by
      rw [hA, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ha]
    have nB : ‖B‖ = b := by
      rw [hB, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hb]
    have nC : ‖C‖ = c := by
      rw [hC, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hc]
    have key : ∀ S X Y Z : ℂ, X = S - Y - Z → ‖X‖ ≤ ‖S‖ + ‖Y‖ + ‖Z‖ := fun S X Y Z e => by
      rw [e]
      linarith [norm_sub_le (S - Y) Z, norm_sub_le S Y]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [norm_add₃_le (a := A) (b := B) (c := C)]
    · linarith [key (A + B + C) A B C (by ring)]
    · linarith [key (A + B + C) B A C (by ring)]
    · linarith [key (A + B + C) C A B (by ring)]
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    set s := max |b - c| |a - t| with hs
    have hs0 : 0 ≤ s := (abs_nonneg _).trans (le_max_left _ _)
    have s₁ : s ≤ b + c := max_le (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    have s₂ : s ≤ a + t := max_le (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    have s₃ := abs_le.1 (le_max_right |b - c| |a - t|)
    rw [← hs] at s₃
    obtain ⟨φ, hφ⟩ := exists_phase_norm_eq hb hc (le_max_left _ _) s₁
    obtain ⟨χ, hχ⟩ := exists_phase_norm_eq ha hs0
      (show |a - s| ≤ t from abs_le.2 ⟨by linarith, by linarith [s₃.2]⟩)
      (show t ≤ a + s by linarith [s₃.1])
    set z := (b : ℂ) + c * Complex.exp (φ * Complex.I) with hz
    have hzarg : (s : ℂ) * Complex.exp (z.arg * Complex.I) = z := by
      have hs' : s = ‖z‖ := hφ.symm
      rw [hs']
      exact Complex.norm_mul_exp_arg_mul_I z
    refine ⟨0, χ - z.arg, χ - z.arg + φ, ?_⟩
    rw [← hχ]
    congr 1
    have e₁ : (s : ℂ) * Complex.exp (χ * Complex.I) =
        z * Complex.exp (((χ - z.arg : ℝ) : ℂ) * Complex.I) := by
      rw [← hzarg, mul_assoc, ← Complex.exp_add]
      congr 2
      rw [hzarg]
      push_cast
      ring
    have e₂ : Complex.exp (((χ - z.arg + φ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((χ - z.arg : ℝ) : ℂ) * Complex.I) * Complex.exp (φ * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e₁, e₂, hz, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    ring

/-- **Range of the effective mass.** With `w i = |U_ei|² m_i`, the column phases can give the value
    `t ≥ 0` exactly when `t`, `w 0`, `w 1`, `w 2` can be the sides of a quadrilateral. The largest
    value is `w 0 + w 1 + w 2`. The smallest is zero, or twice the largest `w i` minus this sum if
    that is positive. -/
theorem exists_effectiveMass_iff (V : PMNSMatrix) {m : Fin 3 → ℝ} (hm : ∀ i, 0 ≤ m i) {t : ℝ}
    (ht : 0 ≤ t) :
    (∃ β, effectiveMass (rephase V β) m = t) ↔
      t ≤ ‖get V 0 0‖ ^ 2 * m 0 + ‖get V 0 1‖ ^ 2 * m 1 + ‖get V 0 2‖ ^ 2 * m 2 ∧
      ‖get V 0 0‖ ^ 2 * m 0 ≤ t + ‖get V 0 1‖ ^ 2 * m 1 + ‖get V 0 2‖ ^ 2 * m 2 ∧
      ‖get V 0 1‖ ^ 2 * m 1 ≤ t + ‖get V 0 0‖ ^ 2 * m 0 + ‖get V 0 2‖ ^ 2 * m 2 ∧
      ‖get V 0 2‖ ^ 2 * m 2 ≤ t + ‖get V 0 0‖ ^ 2 * m 0 + ‖get V 0 1‖ ^ 2 * m 1 := by
  rw [← exists_phases_norm_eq_iff (mul_nonneg (sq_nonneg _) (hm 0))
    (mul_nonneg (sq_nonneg _) (hm 1)) (mul_nonneg (sq_nonneg _) (hm 2)) ht]
  have term : ∀ (β : Fin 3 → ℝ) (i : Fin 3), get (rephase V β) 0 i ^ 2 * (m i : ℂ) =
      ((‖get V 0 i‖ ^ 2 * m i : ℝ) : ℂ) *
        Complex.exp (((2 * ((get V 0 i).arg + β i) : ℝ) : ℂ) * Complex.I) := by
    intro β i
    rw [get_rephase]
    nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I (get V 0 i)]
    rw [show ((2 * ((get V 0 i).arg + β i) : ℝ) : ℂ) * Complex.I =
      (((get V 0 i).arg : ℂ) * Complex.I + β i * Complex.I) +
        (((get V 0 i).arg : ℂ) * Complex.I + β i * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_add]
    push_cast
    ring
  constructor
  · rintro ⟨β, h⟩
    refine ⟨2 * ((get V 0 0).arg + β 0), 2 * ((get V 0 1).arg + β 1),
      2 * ((get V 0 2).arg + β 2), ?_⟩
    rw [← h, effectiveMass_eq, Fin.sum_univ_three, term, term, term]
  · rintro ⟨α, β, γ, h⟩
    refine ⟨![α / 2 - (get V 0 0).arg, β / 2 - (get V 0 1).arg, γ / 2 - (get V 0 2).arg], ?_⟩
    rw [effectiveMass_eq, Fin.sum_univ_three, term, term, term, ← h]
    simp only [cons_val_zero, cons_val_one, cons_val, add_sub_cancel, mul_div_cancel₀, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true]

/-! ## 5. Equal magnitudes in the rows of the muon and the tau

An exchange symmetry of the second and third flavour, or the reflection symmetry of Harrison and
Scott, gives equal magnitudes in the two rows. The data do not have them at the best fit. -/

/-- The rows for `μ` and `τ` have equal magnitudes. The name records the use in this project, as a
    possible consequence of a symmetry of the substrate. No such symmetry is derived. -/
def H_PMNSAnglesFromExactSubstrate (V : PMNSMatrix) : Prop :=
  ∀ i : Fin 3, ‖get V 1 i‖ = ‖get V 2 i‖

/-- The magnitudes in the two rows differ by at most `ε`. For `ε ≥ 1` this holds for every mixing
    matrix, so the statement has content only with a value of `ε`. -/
def H_PMNSAnglesFromSubstrate_eps (V : PMNSMatrix) (ε : ℝ) : Prop :=
  ∀ i : Fin 3, |‖get V 1 i‖ - ‖get V 2 i‖| ≤ ε

/-- Exact equality is the case `ε = 0`. -/
theorem H_PMNSAnglesFromExactSubstrate_iff_eps_zero
    (V : PMNSMatrix) :
    H_PMNSAnglesFromExactSubstrate V ↔
      H_PMNSAnglesFromSubstrate_eps V 0 := by
  unfold H_PMNSAnglesFromExactSubstrate H_PMNSAnglesFromSubstrate_eps
  constructor
  · intro h i
    have h_eq := h i
    rw [h_eq, sub_self, abs_zero]
  · intro h i
    have h_le := h i
    -- |x| ≤ 0 → x = 0
    have h_eq := abs_nonpos_iff.mp h_le
    linarith [h_eq]

/-- Exact equality implies the statement for every tolerance `ε ≥ 0`. -/
theorem H_PMNSAnglesFromExactSubstrate_imp_eps
    (V : PMNSMatrix) (ε : ℝ) (h_eps : 0 ≤ ε)
    (h_exact : H_PMNSAnglesFromExactSubstrate V) :
    H_PMNSAnglesFromSubstrate_eps V ε := by
  intro i
  have h_eq := h_exact i
  rw [h_eq, sub_self, abs_zero]
  exact h_eps

/-- The identity matrix does not have equal rows. -/
theorem identity_does_not_satisfy_exact_substrate_hypothesis :
    ¬ H_PMNSAnglesFromExactSubstrate PMNSMatrix.identity := by
  intro h
  have h1 : ‖get PMNSMatrix.identity 1 1‖ = ‖get PMNSMatrix.identity 2 1‖ := h 1
  -- |[I]_μμ| = 1 (diagonal), |[I]_τμ| = 0 (off-diagonal)
  have h_diag : get PMNSMatrix.identity 1 1 = 1 := identity_diagonal 1
  have h_off : get PMNSMatrix.identity 2 1 = 0 :=
    identity_offdiagonal (by decide : (2 : Fin 3) ≠ 1)
  rw [h_diag, h_off] at h1
  simp at h1

/-- For the identity matrix the statement fails for every `ε < 1`. -/
theorem identity_does_not_satisfy_eps_substrate_hypothesis
    (ε : ℝ) (h_eps : ε < 1) :
    ¬ H_PMNSAnglesFromSubstrate_eps PMNSMatrix.identity ε := by
  intro h
  have h1 := h 1
  have h_diag : get PMNSMatrix.identity 1 1 = 1 := identity_diagonal 1
  have h_off : get PMNSMatrix.identity 2 1 = 0 :=
    identity_offdiagonal (by decide : (2 : Fin 3) ≠ 1)
  rw [h_diag, h_off] at h1
  -- h1 : |‖(1 : ℂ)‖ - ‖(0 : ℂ)‖| ≤ ε
  -- ‖(1 : ℂ)‖ = 1 and ‖(0 : ℂ)‖ = 0, so |1 - 0| = 1 ≤ ε contradicts ε < 1
  have h_norm_one : ‖(1 : ℂ)‖ = 1 := by simp
  have h_norm_zero : ‖(0 : ℂ)‖ = 0 := by simp
  rw [h_norm_one, h_norm_zero] at h1
  norm_num at h1
  linarith

/-! ### The standard parametrization -/

/-- The standard parametrization by three angles and the phase `δ`, without the two Majorana phases.
    `rephase` adds them. -/
def standard (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) : PMNSMatrix where
  toMatrix := standParamAsMatrix θ₁₂ θ₁₃ θ₂₃ δ
  isUnitary := mem_unitaryGroup_iff'.2 (standParamAsMatrix_unitary θ₁₂ θ₁₃ θ₂₃ δ)

theorem norm_add_mul_exp_sq (x y δ : ℝ) :
    ‖(x : ℂ) + y * Complex.exp (Complex.I * δ)‖ ^ 2 = x ^ 2 + y ^ 2 + 2 * x * y * Real.cos δ := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show (x : ℂ) + y * ((Real.cos δ : ℝ) + (Real.sin δ : ℝ) * Complex.I) =
      ((x + y * Real.cos δ : ℝ) : ℂ) + ((y * Real.sin δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  linear_combination y ^ 2 * Real.sin_sq_add_cos_sq δ

/-- The difference of the squared magnitudes in the first column. -/
theorem standard_col0_sq_sub (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) :
    ‖get (standard θ₁₂ θ₁₃ θ₂₃ δ) 1 0‖ ^ 2 - ‖get (standard θ₁₂ θ₁₃ θ₂₃ δ) 2 0‖ ^ 2 =
      (Real.cos θ₂₃ ^ 2 - Real.sin θ₂₃ ^ 2) *
        (Real.sin θ₁₂ ^ 2 - Real.cos θ₁₂ ^ 2 * Real.sin θ₁₃ ^ 2) +
      4 * (Real.sin θ₂₃ * Real.cos θ₂₃) *
        (Real.sin θ₁₂ * Real.cos θ₁₂ * Real.sin θ₁₃ * Real.cos δ) := by
  have h₁ : get (standard θ₁₂ θ₁₃ θ₂₃ δ) 1 0 =
      ((-(Real.sin θ₁₂ * Real.cos θ₂₃) : ℝ) : ℂ) +
        ((-(Real.cos θ₁₂ * Real.sin θ₁₃ * Real.sin θ₂₃) : ℝ) : ℂ) *
          Complex.exp (Complex.I * δ) := by
    simp only [get, standard, standParamAsMatrix, cons_val_zero, cons_val_one]
    push_cast; ring
  have h₂ : get (standard θ₁₂ θ₁₃ θ₂₃ δ) 2 0 =
      ((Real.sin θ₁₂ * Real.sin θ₂₃ : ℝ) : ℂ) +
        ((-(Real.cos θ₁₂ * Real.sin θ₁₃ * Real.cos θ₂₃) : ℝ) : ℂ) *
          Complex.exp (Complex.I * δ) := by
    simp only [get, standard, standParamAsMatrix, cons_val_zero, cons_val]
    push_cast; ring
  rw [h₁, h₂, norm_add_mul_exp_sq, norm_add_mul_exp_sq]
  ring

/-- The difference of the squared magnitudes in the second column. -/
theorem standard_col1_sq_sub (θ₁₂ θ₁₃ θ₂₃ δ : ℝ) :
    ‖get (standard θ₁₂ θ₁₃ θ₂₃ δ) 1 1‖ ^ 2 - ‖get (standard θ₁₂ θ₁₃ θ₂₃ δ) 2 1‖ ^ 2 =
      (Real.cos θ₂₃ ^ 2 - Real.sin θ₂₃ ^ 2) *
        (Real.cos θ₁₂ ^ 2 - Real.sin θ₁₂ ^ 2 * Real.sin θ₁₃ ^ 2) -
      4 * (Real.sin θ₂₃ * Real.cos θ₂₃) *
        (Real.sin θ₁₂ * Real.cos θ₁₂ * Real.sin θ₁₃ * Real.cos δ) := by
  have h₁ : get (standard θ₁₂ θ₁₃ θ₂₃ δ) 1 1 =
      ((Real.cos θ₁₂ * Real.cos θ₂₃ : ℝ) : ℂ) +
        ((-(Real.sin θ₁₂ * Real.sin θ₁₃ * Real.sin θ₂₃) : ℝ) : ℂ) *
          Complex.exp (Complex.I * δ) := by
    simp only [get, standard, standParamAsMatrix, cons_val_one]
    push_cast; ring
  have h₂ : get (standard θ₁₂ θ₁₃ θ₂₃ δ) 2 1 =
      ((-(Real.cos θ₁₂ * Real.sin θ₂₃) : ℝ) : ℂ) +
        ((-(Real.sin θ₁₂ * Real.sin θ₁₃ * Real.cos θ₂₃) : ℝ) : ℂ) *
          Complex.exp (Complex.I * δ) := by
    simp only [get, standard, standParamAsMatrix, cons_val_one, cons_val]
    push_cast; ring
  rw [h₁, h₂, norm_add_mul_exp_sq, norm_add_mul_exp_sq]
  ring

/-- The magnitudes in the third column. -/
theorem standard_col2 {θ₁₂ θ₁₃ θ₂₃ δ : ℝ} (h₁₃ : 0 ≤ Real.cos θ₁₃)
    (h₂₃ : θ₂₃ ∈ Set.Icc 0 (Real.pi / 2)) :
    ‖get (standard θ₁₂ θ₁₃ θ₂₃ δ) 1 2‖ = Real.sin θ₂₃ * Real.cos θ₁₃ ∧
      ‖get (standard θ₁₂ θ₁₃ θ₂₃ δ) 2 2‖ = Real.cos θ₂₃ * Real.cos θ₁₃ := by
  have hs : 0 ≤ Real.sin θ₂₃ :=
    Real.sin_nonneg_of_nonneg_of_le_pi h₂₃.1 (by linarith [h₂₃.2, Real.pi_pos])
  have hc : 0 ≤ Real.cos θ₂₃ :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [h₂₃.1, Real.pi_pos]) h₂₃.2
  constructor
  · have : get (standard θ₁₂ θ₁₃ θ₂₃ δ) 1 2 = ((Real.sin θ₂₃ * Real.cos θ₁₃ : ℝ) : ℂ) := by
      simp [get, standard, standParamAsMatrix]
    rw [this, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hs h₁₃)]
  · have : get (standard θ₁₂ θ₁₃ θ₂₃ δ) 2 2 = ((Real.cos θ₂₃ * Real.cos θ₁₃ : ℝ) : ℂ) := by
      simp [get, standard, standParamAsMatrix]
    rw [this, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hc h₁₃)]

/-- **When the rows are equal.** For `θ₂₃` between `0` and `π/2` and `cos θ₁₃ > 0` the rows of `μ`
    and `τ` have equal magnitudes exactly when `θ₂₃ = π/4` and one of `sin θ₁₂`, `cos θ₁₂`,
    `sin θ₁₃`, `cos δ` is zero. The measured `θ₁₂` and `θ₁₃` make the first three nonzero, so this
    needs `cos δ = 0`. -/
theorem equalRows_standard_iff {θ₁₂ θ₁₃ θ₂₃ δ : ℝ} (h₁₃ : 0 < Real.cos θ₁₃)
    (h₂₃ : θ₂₃ ∈ Set.Icc 0 (Real.pi / 2)) :
    H_PMNSAnglesFromExactSubstrate (standard θ₁₂ θ₁₃ θ₂₃ δ) ↔
      θ₂₃ = Real.pi / 4 ∧ Real.sin θ₁₂ * Real.cos θ₁₂ * Real.sin θ₁₃ * Real.cos δ = 0 := by
  obtain ⟨n₁, n₂⟩ := standard_col2 (θ₁₂ := θ₁₂) (δ := δ) h₁₃.le h₂₃
  constructor
  · intro h
    have hsc : Real.sin θ₂₃ = Real.cos θ₂₃ := by
      have := h 2
      rw [n₁, n₂] at this
      exact mul_right_cancel₀ h₁₃.ne' this
    have hθ : θ₂₃ = Real.pi / 4 := by
      rw [← Real.cos_pi_div_two_sub] at hsc
      have := Real.injOn_cos ⟨by linarith [h₂₃.2], by linarith [h₂₃.1, Real.pi_pos]⟩
        ⟨h₂₃.1, by linarith [h₂₃.2, Real.pi_pos]⟩ hsc
      linarith
    refine ⟨hθ, ?_⟩
    have h0 := standard_col0_sq_sub θ₁₂ θ₁₃ θ₂₃ δ
    rw [h 0, sub_self, hsc, sub_self, zero_mul, zero_add] at h0
    have hc : 0 < Real.cos θ₂₃ := by
      rw [hθ, Real.cos_pi_div_four]; positivity
    rcases mul_eq_zero.1 h0.symm with h' | h'
    · exact absurd h' (by positivity)
    · exact h'
  · rintro ⟨hθ, hz⟩
    have hsc : Real.sin θ₂₃ = Real.cos θ₂₃ := by
      rw [hθ, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have sq : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 - y ^ 2 = 0 → x = y := fun hx hy e =>
      (sq_eq_sq₀ hx hy).1 (sub_eq_zero.1 e)
    intro i
    fin_cases i
    · refine sq (norm_nonneg _) (norm_nonneg _) ?_
      have := standard_col0_sq_sub θ₁₂ θ₁₃ θ₂₃ δ
      rw [hz, hsc, sub_self, zero_mul, mul_zero, add_zero] at this
      exact this
    · refine sq (norm_nonneg _) (norm_nonneg _) ?_
      have := standard_col1_sq_sub θ₁₂ θ₁₃ θ₂₃ δ
      rw [hz, hsc, sub_self, zero_mul, mul_zero, sub_zero] at this
      exact this
    · change ‖get _ 1 2‖ = ‖get _ 2 2‖
      rw [n₁, n₂, hsc]

/-- A tolerance `ε` limits how far `θ₂₃` can be from `π/4`. -/
theorem abs_sin_sub_cos_le_of_eps {θ₁₂ θ₁₃ θ₂₃ δ ε : ℝ} (h₁₃ : 0 ≤ Real.cos θ₁₃)
    (h₂₃ : θ₂₃ ∈ Set.Icc 0 (Real.pi / 2))
    (h : H_PMNSAnglesFromSubstrate_eps (standard θ₁₂ θ₁₃ θ₂₃ δ) ε) :
    |Real.sin θ₂₃ - Real.cos θ₂₃| * Real.cos θ₁₃ ≤ ε := by
  obtain ⟨n₁, n₂⟩ := standard_col2 (θ₁₂ := θ₁₂) (δ := δ) h₁₃ h₂₃
  have := h 2
  rwa [n₁, n₂, ← sub_mul, abs_mul, abs_of_nonneg h₁₃] at this

end SKEFTHawking.NeutrinoMixing
