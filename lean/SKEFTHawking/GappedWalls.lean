import SKEFTHawking.SelfDualModularData
import SKEFTHawking.SU2kOddRigidity

/-!
# Gapped walls and gapped boundaries at the level of modular data

A gapped wall between two topological orders gives a nonzero matrix `W` of multiplicities with
`S_D W = W S_E` and `T_D W = W T_E` (Lan, Wang and Wen, arXiv:1408.6514). A gapped boundary gives
a nonzero vector `z` with `S z = z` and `T z = z`, the multiplicities of the Lagrangian algebra
(Davydov, Müger, Nikshych and Ostrik, arXiv:1009.2117; Kong, arXiv:1307.8244). This file works out
what these linear equations imply for `SelfDualModularData`.

All conditions here are necessary and not sufficient. Lan, Wang and Wen also require nonnegative
integral entries and, for a boundary vector `W`, the inequality `W_a W_b ≤ ∑_c N_ab^c W_c`. This
file omits the inequality, and states integrality only where it is used. The equations alone have
solutions that come from no boundary. For the quantum double of `S₃`, with simple objects
`A, ..., H`, the vector `A + B + C + F` solves the equations, but `C ⊗ F = G + H` contains none of
`A, B, C, F`, so it violates the inequality. For the E8 level 1 state the vector `(1)` solves the
equations and satisfies the inequality, and there is still no gapped boundary (`rankOne_boundary`).
The nonexistence theorems are therefore the ones with physical content: if the equations have no
nonzero solution, there is no gapped wall. Everything here is standard.

The twists of `SelfDualModularData` carry no factor `exp(-2πi c/24)`. The relation is
`(S T)³ = exp(2πi c/8) S²`, so the equations see the central charge modulo 8.
-/

open Finset Matrix
open SKEFTHawking.SelfDualModularData SKEFTHawking.SU2kConcrete SKEFTHawking.SU2kSine
open scoped Real Kronecker

namespace SKEFTHawking.GappedWalls

/-- The equations satisfied by the multiplicity matrix of a gapped wall between `D` and `E`:
`S_D W = W S_E` and `θ_D(a) W_ab = W_ab θ_E(b)`. The zero matrix is a solution, so statements
about walls add `W ≠ 0`. Necessary conditions only. -/
structure IsWall (D E : SelfDualModularData) (W : Matrix (Fin D.n) (Fin E.n) ℂ) : Prop where
  S_comm : D.S * W = W * E.S
  θ_comm : ∀ a b, D.θ a * W a b = W a b * E.θ b

/-- The equations satisfied by the multiplicity vector of a gapped boundary of `D`:
`S z = z` and `θ_a z_a = z_a`. The zero vector is a solution, so statements about boundaries add
`z ≠ 0`. Necessary conditions only. -/
structure IsBoundaryVector (D : SelfDualModularData) (z : Fin D.n → ℂ) : Prop where
  S_fix : D.S *ᵥ z = z
  θ_fix : ∀ a, D.θ a * z a = z a

/-! ## The central charge -/

/-- The phases `exp(2πi c/8)` agree exactly when the central charges differ by a multiple of 8. -/
theorem phase_eq_iff (c c' : ℚ) :
    Complex.exp (2 * π * Complex.I * (c : ℂ) / 8) =
      Complex.exp (2 * π * Complex.I * (c' : ℂ) / 8) ↔ ∃ m : ℤ, c - c' = 8 * m := by
  have hpi : 2 * (π : ℂ) * Complex.I ≠ 0 := Complex.two_pi_I_ne_zero
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : (2 * (π : ℂ) * Complex.I) * ((c : ℂ) - c') = (2 * π * Complex.I) * (8 * m) := by
      linear_combination 8 * h
    exact_mod_cast mul_left_cancel₀ hpi h1
  · have h1 : (c : ℂ) - c' = 8 * m := by exact_mod_cast h
    linear_combination (2 * (π : ℂ) * Complex.I / 8) * h1

/-- The phase is 1 exactly when `c` is a multiple of 8. -/
theorem phase_eq_one_iff (c : ℚ) :
    Complex.exp (2 * π * Complex.I * (c : ℂ) / 8) = 1 ↔ ∃ m : ℤ, c = 8 * m := by
  simpa using phase_eq_iff c 0

section Wall

variable {D E F : SelfDualModularData}

/-- **A gapped wall matches the phases** `exp(2πi c/8)` of the two sides. -/
theorem IsWall.phase_eq {W : Matrix (Fin D.n) (Fin E.n) ℂ} (h : IsWall D E W) (hW : W ≠ 0) :
    Complex.exp (2 * π * Complex.I * (D.c : ℂ) / 8) =
      Complex.exp (2 * π * Complex.I * (E.c : ℂ) / 8) := by
  have hT : diagonal D.θ * W = W * diagonal E.θ := by
    ext a b
    rw [diagonal_mul, mul_diagonal, h.θ_comm]
  have h1 : (D.S * diagonal D.θ) * W = W * (E.S * diagonal E.θ) := by
    rw [Matrix.mul_assoc, hT, ← Matrix.mul_assoc, h.S_comm, Matrix.mul_assoc]
  have hp : ∀ n : ℕ, (D.S * diagonal D.θ) ^ n * W = W * (E.S * diagonal E.θ) ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have h3 := hp 3
  rw [D.modular_rel, E.modular_rel, pow_two, pow_two, D.S_sq, E.S_sq, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at h3
  exact smul_left_injective ℂ hW h3

/-- **Central charge matching.** A nonzero solution of the wall equations forces
`c_D - c_E ∈ 8ℤ`. Instance: the identity wall `isWall_one`. -/
theorem IsWall.central_charge {W : Matrix (Fin D.n) (Fin E.n) ℂ} (h : IsWall D E W)
    (hW : W ≠ 0) : ∃ m : ℤ, D.c - E.c = 8 * m :=
  (phase_eq_iff _ _).mp (h.phase_eq hW)

/-- The identity matrix is a wall from `D` to itself (the transparent wall). -/
theorem isWall_one (D : SelfDualModularData) : IsWall D D 1 where
  S_comm := by rw [Matrix.mul_one, Matrix.one_mul]
  θ_comm a b := by
    rcases eq_or_ne a b with rfl | hab
    · exact mul_comm _ _
    · rw [Matrix.one_apply_ne hab, mul_zero, zero_mul]

/-- Solutions of the wall equations compose by matrix multiplication (fusion of walls). -/
theorem IsWall.comp {W₁ : Matrix (Fin D.n) (Fin E.n) ℂ} {W₂ : Matrix (Fin E.n) (Fin F.n) ℂ}
    (h₁ : IsWall D E W₁) (h₂ : IsWall E F W₂) : IsWall D F (W₁ * W₂) where
  S_comm := by
    rw [← Matrix.mul_assoc, h₁.S_comm, Matrix.mul_assoc, h₂.S_comm, Matrix.mul_assoc]
  θ_comm a b := by
    rw [Matrix.mul_apply, mul_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, h₁.θ_comm, mul_assoc, h₂.θ_comm, mul_assoc]

/-- The wall equation for `S` in the form `S_D W S_E = W`. -/
theorem wall_S_iff (W : Matrix (Fin D.n) (Fin E.n) ℂ) :
    D.S * W = W * E.S ↔ D.S * W * E.S = W := by
  constructor
  · intro h
    rw [h, Matrix.mul_assoc, E.S_sq, Matrix.mul_one]
  · intro h
    calc D.S * W = D.S * W * (E.S * E.S) := by rw [E.S_sq, Matrix.mul_one]
      _ = W * E.S := by rw [← Matrix.mul_assoc, h]

/-- **The vacuum line ends on the wall.** If all vacuum-row entries of both `S`-matrices are
positive (true for unitary theories), a nonzero entrywise nonnegative solution has `W_00 > 0`. The
twists are not used: only `S_D W = W S_E` enters. Instance: `su2k4_dType_nonneg`. -/
theorem IsWall.vac_pos {W : Matrix (Fin D.n) (Fin E.n) ℝ}
    (h : IsWall D E (W.map (fun x : ℝ => (x : ℂ))))
    (hD : ∀ a, 0 < (D.S D.vac a).re) (hE : ∀ b, 0 < (E.S E.vac b).re)
    (h0 : ∀ a b, 0 ≤ W a b) (hW : W ≠ 0) : 0 < W D.vac E.vac := by
  have e := congrFun (congrFun ((wall_S_iff _).mp h.S_comm) D.vac) E.vac
  have reD : ∀ a, D.S D.vac a = (((D.S D.vac a).re : ℝ) : ℂ) := fun a =>
    (Complex.conj_eq_iff_re.mp (D.S_real _ _)).symm
  have reE : ∀ b, E.S b E.vac = (((E.S E.vac b).re : ℝ) : ℂ) := fun b => by
    rw [E.symm_apply b]
    exact (Complex.conj_eq_iff_re.mp (E.S_real _ _)).symm
  have e' : W D.vac E.vac =
      ∑ b, (∑ a, (D.S D.vac a).re * W a b) * (E.S E.vac b).re := by
    have : ((W D.vac E.vac : ℝ) : ℂ) =
        ((∑ b, (∑ a, (D.S D.vac a).re * W a b) * (E.S E.vac b).re : ℝ) : ℂ) := by
      rw [Matrix.mul_apply] at e
      simp only [Matrix.mul_apply, Matrix.map_apply] at e
      rw [← e]
      push_cast
      refine sum_congr rfl fun b _ => ?_
      rw [← reE b]
      congr 1
      exact sum_congr rfl fun a _ => by rw [← reD a]
    exact_mod_cast this
  obtain ⟨a, b, hab⟩ : ∃ a b, W a b ≠ 0 := by
    by_contra! hc
    exact hW (by ext a b; exact hc a b)
  have hin : ∀ b, 0 ≤ ∑ a, (D.S D.vac a).re * W a b := fun b =>
    sum_nonneg fun a _ => mul_nonneg (hD a).le (h0 a b)
  rw [e']
  refine sum_pos' (fun b _ => mul_nonneg (hin b) (hE b).le) ⟨b, mem_univ _, ?_⟩
  refine mul_pos (sum_pos' (fun a _ => mul_nonneg (hD a).le (h0 a b)) ⟨a, mem_univ _, ?_⟩) (hE b)
  exact mul_pos (hD a) (lt_of_le_of_ne (h0 a b) (Ne.symm hab))

/-- Composition of nonnegative nonzero solutions is again nonzero: the vacuum entry of the product
is positive. Positivity of the vacuum rows is the condition of `IsWall.vac_pos`. -/
theorem IsWall.comp_vac_pos {W₁ : Matrix (Fin D.n) (Fin E.n) ℝ}
    {W₂ : Matrix (Fin E.n) (Fin F.n) ℝ}
    (h₁ : IsWall D E (W₁.map (fun x : ℝ => (x : ℂ))))
    (h₂ : IsWall E F (W₂.map (fun x : ℝ => (x : ℂ))))
    (hD : ∀ a, 0 < (D.S D.vac a).re) (hE : ∀ a, 0 < (E.S E.vac a).re)
    (hF : ∀ a, 0 < (F.S F.vac a).re)
    (p₁ : ∀ a b, 0 ≤ W₁ a b) (p₂ : ∀ a b, 0 ≤ W₂ a b) (n₁ : W₁ ≠ 0) (n₂ : W₂ ≠ 0) :
    0 < (W₁ * W₂) D.vac F.vac := by
  rw [Matrix.mul_apply]
  exact sum_pos' (fun j _ => mul_nonneg (p₁ _ j) (p₂ j _))
    ⟨E.vac, mem_univ _, mul_pos (h₁.vac_pos hD hE p₁ n₁) (h₂.vac_pos hE hF p₂ n₂)⟩

/-- **Folding.** A solution of the wall equations between `D` and `E` is the same as a vector on
pairs of labels that is fixed by `S_D ⊗ conj S_E` and supported where `θ_D(a) conj θ_E(b) = 1`.
These are the boundary equations of the stack of `D` with the mirror image of `E`. -/
theorem isWall_iff_folded (W : Matrix (Fin D.n) (Fin E.n) ℂ) :
    IsWall D E W ↔
      (D.S ⊗ₖ E.S.map (starRingEnd ℂ)) *ᵥ (fun p : Fin D.n × Fin E.n => W p.1 p.2) =
          (fun p => W p.1 p.2) ∧
        ∀ a b, W a b ≠ 0 → D.θ a * (starRingEnd ℂ) (E.θ b) = 1 := by
  have key : ∀ p : Fin D.n × Fin E.n,
      ((D.S ⊗ₖ E.S.map (starRingEnd ℂ)) *ᵥ fun p : Fin D.n × Fin E.n => W p.1 p.2) p =
        (D.S * W * E.S) p.1 p.2 := by
    rintro ⟨a, b⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.map_apply, Matrix.mul_apply, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [E.S_real, E.symm_apply b j]
    ring
  have unit : ∀ b, E.θ b * (starRingEnd ℂ) (E.θ b) = 1 := fun b => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, E.θ_unit]
    norm_num
  constructor
  · intro h
    refine ⟨funext fun p => ?_, fun a b hab => ?_⟩
    · rw [key, (wall_S_iff W).mp h.S_comm]
    · have h1 : D.θ a = E.θ b := mul_right_cancel₀ hab (by rw [h.θ_comm, mul_comm])
      rw [h1, unit]
  · rintro ⟨h1, h2⟩
    refine ⟨(wall_S_iff W).mpr ?_, fun a b => ?_⟩
    · ext a b
      rw [← key (a, b), h1]
    · by_cases hab : W a b = 0
      · rw [hab, mul_zero, zero_mul]
      · linear_combination (E.θ b * W a b) * h2 a b hab - (D.θ a * W a b) * unit b

end Wall

/-! ## Gapped boundaries -/

section Boundary

variable {D : SelfDualModularData}

/-- **A gapped boundary forces `c ∈ 8ℤ`.** Instances: `toric_boundary` and
`rankOne_boundary`. -/
theorem IsBoundaryVector.central_charge {z : Fin D.n → ℂ} (h : IsBoundaryVector D z)
    (hz : z ≠ 0) : ∃ m : ℤ, D.c = 8 * m := by
  have h1 : (D.S * diagonal D.θ) *ᵥ z = z := by
    have hT : diagonal D.θ *ᵥ z = z := by
      ext a
      rw [mulVec_diagonal, h.θ_fix]
    rw [← mulVec_mulVec, hT, h.S_fix]
  have h3 : (D.S * diagonal D.θ) ^ 3 *ᵥ z = z := by
    simp only [pow_succ, pow_zero, Matrix.one_mul, ← mulVec_mulVec] at h1 ⊢
    simp only [h1]
  rw [D.modular_rel, pow_two, D.S_sq, smul_mulVec, one_mulVec] at h3
  refine (phase_eq_one_iff _).mp (smul_left_injective ℂ hz ?_)
  simpa using h3

/-- If `c` is not a multiple of 8, the boundary equations have only the zero solution. -/
theorem IsBoundaryVector.eq_zero {z : Fin D.n → ℂ} (h : IsBoundaryVector D z)
    (hc : ∀ m : ℤ, D.c ≠ 8 * m) : z = 0 := by
  by_contra hz
  obtain ⟨m, hm⟩ := h.central_charge hz
  exact hc m hm

/-- If `c_D - c_E` is not a multiple of 8, the wall equations have only the zero solution. -/
theorem IsWall.eq_zero {E : SelfDualModularData} {W : Matrix (Fin D.n) (Fin E.n) ℂ}
    (h : IsWall D E W) (hc : ∀ m : ℤ, D.c - E.c ≠ 8 * m) : W = 0 := by
  by_contra hW
  obtain ⟨m, hm⟩ := h.central_charge hW
  exact hc m hm

/-- **Dimension condition.** `∑ d_a z_a = z_0 / S_00`. Here `1 / S_00` is the total quantum
dimension, so with `z_0 = 1` this is the Lagrangian condition `dim L = √(∑ d_a²)`. -/
theorem IsBoundaryVector.dim_condition {z : Fin D.n → ℂ} (h : IsBoundaryVector D z) :
    ∑ a, D.d a * z a = z D.vac / D.S D.vac D.vac := by
  have e : ∑ a, D.S D.vac a * z a = z D.vac := congrFun h.S_fix D.vac
  rw [← e, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [D.d_eq a]
  change D.S D.vac a / D.S D.vac D.vac * z a = _
  ring

/-- **The vacuum condenses.** If all vacuum-row entries of `S` are positive (true for unitary
theories), a nonzero nonnegative solution of `S z = z` has `z_0 > 0`. The twists are not used. -/
theorem IsBoundaryVector.vac_pos {z : Fin D.n → ℝ}
    (h : IsBoundaryVector D (fun a => (z a : ℂ)))
    (hD : ∀ a, 0 < (D.S D.vac a).re) (h0 : ∀ a, 0 ≤ z a) (hz : z ≠ 0) : 0 < z D.vac := by
  have e : ∑ a, D.S D.vac a * (z a : ℂ) = (z D.vac : ℂ) := congrFun h.S_fix D.vac
  have e' : z D.vac = ∑ a, (D.S D.vac a).re * z a := by
    have := congrArg Complex.re e
    simpa [Complex.re_sum, Complex.mul_re] using this.symm
  obtain ⟨a, ha⟩ : ∃ a, z a ≠ 0 := by
    by_contra! hc
    exact hz (funext hc)
  rw [e']
  exact sum_pos' (fun a _ => mul_nonneg (hD a).le (h0 a))
    ⟨a, mem_univ _, mul_pos (hD a) (lt_of_le_of_ne (h0 a) (Ne.symm ha))⟩

end Boundary

/-! ## SU(2)_k, Ising and Fibonacci -/

/-- The central charge of `SU(2)_k` is `3k/(k+2)`. -/
theorem su2k_c (k : ℕ) : (su2kModular k).c = 3 * k / (k + 2) := rfl

/-- The vacuum row of the `SU(2)_k` `S`-matrix is positive, the condition of `IsWall.vac_pos`,
`IsWall.comp_vac_pos` and `IsBoundaryVector.vac_pos`. -/
theorem su2k_vac_row_pos (k : ℕ) (a : Fin (su2kModular k).n) :
    0 < ((su2kModular k).S (su2kModular k).vac a).re :=
  sineS_vacuum_pos k a

/-- The central charges of `SU(2)_k` lie in `[0, 3)`. -/
theorem su2k_c_mem (k : ℕ) : 0 ≤ (su2kModular k).c ∧ (su2kModular k).c < 3 := by
  have hk : (0 : ℚ) < (k : ℚ) + 2 := by positivity
  rw [su2k_c]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hk]
  linarith

/-- The central charge of `SU(2)_k` is strictly increasing in `k`. -/
theorem su2k_c_strictMono : StrictMono fun k : ℕ => (su2kModular k).c := by
  intro j k hjk
  have hj : (0 : ℚ) < (j : ℚ) + 2 := by positivity
  have hk : (0 : ℚ) < (k : ℚ) + 2 := by positivity
  have h : (j : ℚ) < k := by exact_mod_cast hjk
  change (su2kModular j).c < (su2kModular k).c
  rw [su2k_c, su2k_c, div_lt_div_iff₀ hj hk]
  nlinarith

/-- **No gapped wall between different levels.** For `k ≠ k'` the wall equations between `SU(2)_k`
and `SU(2)_k'` have only the zero solution. -/
theorem su2k_no_wall {k k' : ℕ} (hk : k ≠ k')
    {W : Matrix (Fin (su2kModular k).n) (Fin (su2kModular k').n) ℂ}
    (h : IsWall (su2kModular k) (su2kModular k') W) : W = 0 := by
  refine h.eq_zero fun m hm => hk (su2k_c_strictMono.injective ?_)
  have h1 := su2k_c_mem k
  have h2 := su2k_c_mem k'
  have hlt : (m : ℚ) < 1 := by linarith
  have hgt : (-1 : ℚ) < m := by linarith
  have hlt' : m < 1 := by exact_mod_cast hlt
  have hgt' : -1 < m := by exact_mod_cast hgt
  have h0 : m = 0 := by omega
  rw [h0] at hm
  push_cast at hm
  change (su2kModular k).c = (su2kModular k').c
  linarith

/-- **`SU(2)_k` has no gapped boundary** for `k ≥ 1`: the boundary equations have only the zero
solution. At `k = 0` the theory is trivial and `z = 1` is a solution. -/
theorem su2k_no_boundary {k : ℕ} (hk : 1 ≤ k) {z : Fin (su2kModular k).n → ℂ}
    (h : IsBoundaryVector (su2kModular k) z) : z = 0 := by
  refine h.eq_zero fun m hm => ?_
  have h1 := su2k_c_mem k
  have h2 : (su2kModular 0).c < (su2kModular k).c := su2k_c_strictMono (by omega)
  have h3 := (su2k_c_mem 0).1
  have hlt : (m : ℚ) < 1 := by linarith
  have hgt : (0 : ℚ) < m := by linarith
  have hlt' : m < 1 := by exact_mod_cast hlt
  have hgt' : 0 < m := by exact_mod_cast hgt
  omega

/-- A rational number strictly between `8 j` and `8 (j + 1)` is not a multiple of 8. -/
private theorem not_mul_eight {c : ℚ} (j : ℤ) (h1 : 8 * (j : ℚ) < c) (h2 : c < 8 * (j + 1)) :
    ∀ m : ℤ, c ≠ 8 * m := by
  intro m hm
  have a : (j : ℚ) < m := by linarith
  have b : (m : ℚ) < j + 1 := by linarith
  have a' : j < m := by exact_mod_cast a
  have b' : m < j + 1 := by exact_mod_cast b
  omega

/-- **Ising and `SU(2)_2` share `S`, `d` and `N`, and still have no gapped wall between them**:
their central charges `1/2` and `3/2` differ by 1. -/
theorem ising_su2k2_no_wall :
    isingModular.toModularTensorData = su2k2Modular.toModularTensorData ∧
      ∀ W : Matrix (Fin isingModular.n) (Fin su2k2Modular.n) ℂ,
        IsWall isingModular su2k2Modular W → W = 0 := by
  refine ⟨ising_vs_su2k2.1, fun W h => h.eq_zero (not_mul_eight (-1) ?_ ?_)⟩ <;>
    rw [ising_vs_su2k2.2.1, ising_vs_su2k2.2.2.1] <;> norm_num

/-- The Ising theory, `c = 1/2`, has no gapped boundary. -/
theorem ising_no_boundary {z : Fin isingModular.n → ℂ} (h : IsBoundaryVector isingModular z) :
    z = 0 := by
  refine h.eq_zero (not_mul_eight 0 ?_ ?_) <;> rw [ising_vs_su2k2.2.1] <;> norm_num

/-- The Fibonacci theory, `c = 14/5`, has no gapped boundary. -/
theorem fib_no_boundary {z : Fin fibModular.n → ℂ} (h : IsBoundaryVector fibModular z) :
    z = 0 := by
  have hc : fibModular.c = 14 / 5 := rfl
  refine h.eq_zero (not_mul_eight 0 ?_ ?_) <;> rw [hc] <;> norm_num

/-- At odd level every normalized nonnegative integral solution of the wall equations from
`SU(2)_k` to itself is the transparent one. At `k = 4` this fails: `su2k4_dType_wall`. -/
theorem su2k_odd_wall_eq_one {k : ℕ} (hk : Odd k) (W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ)
    (h0 : W 0 0 = 1)
    (h : IsWall (su2kModular k) (su2kModular k) (W.map (Nat.cast : ℕ → ℂ))) : W = 1 := by
  refine SU2kOddRigidity.odd_level_rigidity k hk W h0 h.S_comm.symm ?_
  ext a b
  rw [mul_diagonal, diagonal_mul]
  exact (h.θ_comm a b).symm

/-! ## Examples with nonzero solutions -/

/-- The transparent wall of `SU(2)_3` is a nonzero solution. -/
theorem su2k3_wall : IsWall (su2kModular 3) (su2kModular 3) 1 ∧
    (1 : Matrix (Fin (su2kModular 3).n) (Fin (su2kModular 3).n) ℂ) ≠ 0 := by
  refine ⟨isWall_one _, fun h => ?_⟩
  have := congrFun (congrFun h (su2kModular 3).vac) (su2kModular 3).vac
  rw [Matrix.one_apply_eq] at this
  exact one_ne_zero this

/-- The D-type modular invariant `|χ₀ + χ₄|² + 2|χ₂|²` of `SU(2)_4`. -/
def dInvariant4 : Matrix (Fin 5) (Fin 5) ℂ :=
  !![1, 0, 0, 0, 1;
     0, 0, 0, 0, 0;
     0, 0, 2, 0, 0;
     0, 0, 0, 0, 0;
     1, 0, 0, 0, 1]

/-- **A non-transparent solution**: the D-type invariant solves the wall equations from `SU(2)_4`
to itself, and it is not the identity. -/
theorem su2k4_dType_wall :
    IsWall su2k4Modular su2k4Modular dInvariant4 ∧ dInvariant4 ≠ 1 := by
  have t0 : su2kTheta 4 0 = 1 := su2kTheta_zero 4
  have t4 : su2kTheta 4 4 = 1 := by
    rw [su2kTheta, ← Complex.exp_two_pi_mul_I]
    congr 1
    rw [show (((4 : Fin 5) : ℕ) : ℂ) = 4 by norm_num]
    push_cast
    ring
  refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
  · change toC S_k4 * dInvariant4 = dInvariant4 * toC S_k4
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five, dInvariant4, toC, S_k4, M_k4] <;> ring
  · change ∀ a b : Fin 5, su2kTheta 4 a * dInvariant4 a b = dInvariant4 a b * su2kTheta 4 b
    intro a b
    fin_cases a <;> fin_cases b <;> simp [dInvariant4, t0, t4, mul_comm]
  · have := congrFun (congrFun h 0) 4
    simp [dInvariant4] at this

/-- `dInvariant4` with real entries, for the statements about nonnegative solutions. -/
def dInvariant4Real : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 1;
     0, 0, 0, 0, 0;
     0, 0, 2, 0, 0;
     0, 0, 0, 0, 0;
     1, 0, 0, 0, 1]

/-- The D-type invariant of `SU(2)_4` satisfies every hypothesis of `IsWall.vac_pos`, and of
`IsWall.comp_vac_pos` when it is composed with itself. -/
theorem su2k4_dType_nonneg :
    IsWall su2k4Modular su2k4Modular (dInvariant4Real.map (fun x : ℝ => (x : ℂ))) ∧
      (∀ a, 0 < (su2k4Modular.S su2k4Modular.vac a).re) ∧
      (∀ a b, 0 ≤ dInvariant4Real a b) ∧ dInvariant4Real ≠ 0 := by
  have e : dInvariant4Real.map (fun x : ℝ => (x : ℂ)) = dInvariant4 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [dInvariant4Real, dInvariant4]
  refine ⟨?_, ?_, ?_, fun h => ?_⟩
  · have h := su2k4_dType_wall.1
    rw [← e] at h
    exact h
  · change ∀ a : Fin 5, 0 < ((S_k4 0 a : ℝ) : ℂ).re
    intro a
    rw [Complex.ofReal_re, S_k4_eq_sine]
    exact sineS_vacuum_pos 4 a
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [dInvariant4Real]
  · have := congrFun (congrFun h 0) 0
    simp [dInvariant4Real] at this

/-- The `S`-matrix of the toric code in the order `1, e, m, ψ`. -/
noncomputable def toricS : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, 1 / 2, 1 / 2, 1 / 2;
     1 / 2, 1 / 2, -1 / 2, -1 / 2;
     1 / 2, -1 / 2, 1 / 2, -1 / 2;
     1 / 2, -1 / 2, -1 / 2, 1 / 2]

/-- The fusion rules of the toric code: the group law of `ℤ/2 × ℤ/2`. -/
def toricFusion (i j m : Fin 4) : ℕ :=
  if (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] : Fin 4 → Fin 4 → Fin 4) i j = m
    then 1 else 0

/-- **Toric code modular data**: twists `(1, 1, 1, -1)` and `c = 0`. -/
noncomputable def toricModular : SelfDualModularData :=
  SelfDualModularData.ofReal 4 (by norm_num) toricS (fun _ => 1) toricFusion ![1, 1, 1, -1] 0
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [toricS])
    (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [toricS, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num)
    (by simp [toricS])
    (by intro l; fin_cases l <;> simp [toricS])
    (by
      intro i j m
      fin_cases i <;> fin_cases j <;> fin_cases m <;>
        simp [toricS, toricFusion, Fin.sum_univ_four] <;> norm_num)
    (by intro i; fin_cases i <;> simp [toricS])
    rfl
    (by intro i; fin_cases i <;> simp)
    (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [toricS, Fin.sum_univ_four] <;> norm_num)

/-- **The toric code boundary that condenses `e`**: `z = (1, 1, 0, 0)` solves the boundary
equations. This is an integral instance of every hypothesis on boundary vectors used above. -/
theorem toric_boundary :
    IsBoundaryVector toricModular (fun a => ((![1, 1, 0, 0] : Fin 4 → ℝ) a : ℂ)) ∧
      ∀ a, 0 < (toricModular.S toricModular.vac a).re := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change toC toricS *ᵥ (fun a : Fin 4 => ((![1, 1, 0, 0] : Fin 4 → ℝ) a : ℂ)) = _
    ext a
    fin_cases a <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, toC, toricS] <;> norm_num
  · change ∀ a : Fin 4, (![1, 1, 1, -1] : Fin 4 → ℂ) a * ((![1, 1, 0, 0] : Fin 4 → ℝ) a : ℂ) = _
    intro a
    fin_cases a <;> simp
  · change ∀ a : Fin 4, 0 < ((toricS 0 a : ℝ) : ℂ).re
    intro a
    fin_cases a <;> simp [toricS]

private theorem one_fin_one_apply (i j : Fin 1) : (1 : Matrix (Fin 1) (Fin 1) ℝ) i j = 1 := by
  rw [Subsingleton.elim i j, Matrix.one_apply_eq]

/-- **Rank one modular data**: `S = (1)`, `θ = (1)` and `c = 8 m`. For `m = 0` this is the trivial
theory. For `m = 1` these are the modular data of the E8 level 1 state, which has no anyons and
`c = 8`. -/
noncomputable def rankOneModular (m : ℤ) : SelfDualModularData :=
  SelfDualModularData.ofReal 1 one_pos 1 (fun _ => 1) (fun _ _ _ => 1) (fun _ => 1) (8 * m)
    Matrix.transpose_one (by rw [Matrix.transpose_one, Matrix.one_mul])
    (by simp) (by simp [one_fin_one_apply])
    (by simp [one_fin_one_apply])
    (by simp [one_fin_one_apply])
    rfl (by simp)
    (by
      have hx : Complex.exp (2 * π * Complex.I * ((8 * m : ℚ) : ℂ) / 8) = 1 :=
        (phase_eq_one_iff _).mpr ⟨m, rfl⟩
      intro i j
      rw [hx]
      simp [one_fin_one_apply])

/-- **The condition `c ∈ 8ℤ` is sharp for the data.** For every integer `m` the rank one datum with
central charge `8 m` has the boundary vector `(1)`, which is integral and positive. So the boundary
equations see `c` modulo 8 and nothing finer. They are not sufficient for a boundary: for `m = 1`
these are the data of the E8 level 1 state, which has no gapped boundary because its central charge
is not zero. -/
theorem rankOne_boundary (m : ℤ) :
    (rankOneModular m).c = 8 * m ∧ IsBoundaryVector (rankOneModular m) (fun _ => 1) ∧
      (fun _ => 1 : Fin (rankOneModular m).n → ℂ) ≠ 0 := by
  refine ⟨rfl, ⟨?_, ?_⟩, fun h => one_ne_zero (congrFun h (rankOneModular m).vac)⟩
  · change toC (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun _ : Fin 1 => (1 : ℂ)) = _
    ext a
    simp [Matrix.mulVec, dotProduct, toC, Fin.fin_one_eq_zero]
  · change ∀ _ : Fin 1, (1 : ℂ) * 1 = 1
    intro _
    exact one_mul _

/-! ## The Gauss sum: mirror image and stacking -/

/-- The mirror image of a datum: the same `S`, conjugate twists, opposite central charge. -/
noncomputable def mirror (D : SelfDualModularData) : SelfDualModularData where
  toModularTensorData := D.toModularTensorData
  S_symm := D.S_symm
  S_orth := D.S_orth
  S_vacuum_pos := D.S_vacuum_pos
  S_vacuum_ne := D.S_vacuum_ne
  verlinde_eq := D.verlinde_eq
  d_eq := D.d_eq
  θ i := (starRingEnd ℂ) (D.θ i)
  θ_vacuum := by rw [D.θ_vacuum, map_one]
  θ_unit i := by rw [Complex.norm_conj, D.θ_unit]
  c := -D.c
  modular_rel := by
    have hS : (starRingEnd ℂ).mapMatrix D.S = D.S := by
      ext i j
      exact D.S_real i j
    have hT : (starRingEnd ℂ).mapMatrix (diagonal D.θ) =
        diagonal fun i => (starRingEnd ℂ) (D.θ i) := by
      rw [RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
    have h := congrArg (starRingEnd ℂ).mapMatrix D.modular_rel
    rw [map_pow, map_mul, hS, hT] at h
    rw [h]
    ext i j
    have hp : (starRingEnd ℂ) (Complex.exp (2 * π * Complex.I * (D.c : ℂ) / 8)) =
        Complex.exp (2 * π * Complex.I * ((-D.c : ℚ) : ℂ) / 8) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_ratCast]
      push_cast
      ring
    have hS2 : (starRingEnd ℂ) ((D.S ^ 2) i j) = (D.S ^ 2) i j := by
      have := congrFun (congrFun (map_pow (starRingEnd ℂ).mapMatrix D.S 2) i) j
      rw [hS] at this
      exact this
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, map_mul, hp, hS2]

/-- The normalized Gauss sum `S_00 ∑ d_a² θ_a`. -/
noncomputable def gaussPhase (D : SelfDualModularData) : ℂ :=
  D.S D.vac D.vac * ∑ a, D.d a ^ 2 * D.θ a

/-- The normalized Gauss sum is `exp(2πi c/8)`. -/
theorem gaussPhase_eq (D : SelfDualModularData) :
    gaussPhase D = Complex.exp (2 * π * Complex.I * (D.c : ℂ) / 8) :=
  D.gauss_sum

/-- The mirror image conjugates the normalized Gauss sum. -/
theorem gaussPhase_mirror (D : SelfDualModularData) :
    gaussPhase (mirror D) = (starRingEnd ℂ) (gaussPhase D) := by
  have h : ∀ a, (starRingEnd ℂ) (D.d a ^ 2 * D.θ a) =
      D.d a ^ 2 * (starRingEnd ℂ) (D.θ a) := fun a => by
    rw [map_mul, map_pow, D.d_eq a, map_div₀, D.S_real, D.S_real]
  rw [gaussPhase, gaussPhase, map_mul, map_sum, D.S_real]
  exact congrArg (D.S D.vac D.vac * ·) (sum_congr rfl fun a _ => (h a).symm)

/-- **The Gauss sum is multiplicative under stacking**: the sum over pairs of labels, with the
products of the vacuum entries, dimensions and twists, is the product of the two Gauss sums. -/
theorem gaussPhase_stack (D E : SelfDualModularData) :
    (D.S D.vac D.vac * E.S E.vac E.vac) *
        ∑ p : Fin D.n × Fin E.n, (D.d p.1 * E.d p.2) ^ 2 * (D.θ p.1 * E.θ p.2) =
      gaussPhase D * gaussPhase E := by
  have h : ∑ p : Fin D.n × Fin E.n, (D.d p.1 * E.d p.2) ^ 2 * (D.θ p.1 * E.θ p.2) =
      (∑ a, D.d a ^ 2 * D.θ a) * ∑ b, E.d b ^ 2 * E.θ b := by
    rw [sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [h, gaussPhase, gaussPhase]
  ring

/-- A gapped wall between `D` and `E` makes the Gauss sum of the folded theory, `D` stacked with the
mirror image of `E`, equal to 1. -/
theorem IsWall.gaussPhase_folded {D E : SelfDualModularData}
    {W : Matrix (Fin D.n) (Fin E.n) ℂ} (h : IsWall D E W) (hW : W ≠ 0) :
    gaussPhase D * gaussPhase (mirror E) = 1 := by
  rw [gaussPhase_eq D, h.phase_eq hW, gaussPhase_eq (mirror E), ← Complex.exp_add]
  change Complex.exp (_ + 2 * π * Complex.I * ((-E.c : ℚ) : ℂ) / 8) = 1
  rw [← Complex.exp_zero]
  congr 1
  push_cast
  ring

end SKEFTHawking.GappedWalls
