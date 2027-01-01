import SKEFTHawking.FKLW.ReadRezayiK5GeneratingSet
import SKEFTHawking.FKLW.ReadRezayiK7GeneratingSet
import SKEFTHawking.FKLW.SU2BCHBracketClosure
import SKEFTHawking.FKLW.FibRepInfiniteOrder
import SKEFTHawking.FKLW.AharonovAradLemma6

/-!
# The three-strand braid representation of SU(2) at level k and its density

Three spin-1/2 anyons of SU(2) at level `k` with total spin 1/2 have a two-dimensional space. With
`n = k + 2`, loop value `d = 2 cos (π/n)` and phase `q = e^{iπ/n}` the braid generators, scaled to
determinant one, are

`s₁ = i (q - U₁)`, `s₂ = i (q - U₂)`, `U₁ = d e₁₁`, `U₂ = F U₁ F`,

where `U₁, U₂` satisfy the Temperley-Lieb relations and `F` is the recoupling matrix with the first
row `(1, √(d² - 1)) / d`. These are the matrices `A + A⁻¹ U_j` with `A = i e^{iπ/(2n)}`, up to the
common factor `e^{iπ/(2n)}` (`braid_kauffman_form`).

* `hadamard_T_RR5_not_braid`, `hadamard_T_RR7_not_braid`: **no nonzero multiples of the two
  matrices of the sets in `ReadRezayiK5GeneratingSet.lean` and `ReadRezayiK7GeneratingSet.lean`
  satisfy the braid relation.** So those sets are not braid generators.
* `I_smul_recoupling_two`, `level_eq_two_of_smul_recoupling`: the Hadamard matrix is a multiple of
  the recoupling matrix for `k = 2` and for no other level `k ≥ 1`.
* `braidRep`: the homomorphism from the braid group on three strands to `SU(2)`, for every `k ≥ 1`.
* `trace_braid_mul_inv`: `tr (s₁ s₂⁻¹) = 1 - 2 cos (2π/n)`.
* `isOfFinOrder_braid_mul_inv_iff`: for `k ≥ 2` the element `s₁ s₂⁻¹` has finite order exactly for
  `k = 2, 4, 8`.
* `eq_top_of_not_commute`: an infinite closed subgroup of `SU(2)` with two elements that do not
  commute and have nonzero trace is all of `SU(2)`.
* `denseRange_braidRep`: **the image of the braid group is dense in `SU(2)` for every `k ≥ 3` except
  `k = 4` and `k = 8`.**

## Scope

For `k = 1` the second state of the space is not admissible in SU(2) at level 1 and `s₁ = s₂`; the
statements that include it concern the matrices only. That the image is finite for `k = 2, 4, 8`
is not proved here. Only the order of `s₁ s₂⁻¹` is found at these levels.
The comparison with the Hadamard matrix is for the recoupling matrix in this basis. A diagonal
change of basis keeps the absolute values of its entries, and `1/d = 1/√2` holds only for `k = 2`.
The anyons of the Read-Rezayi states differ from the SU(2) anyons by phases. This file has no
statement about these phases or about a physical state.

## Credit

Density at these levels is due to M. Freedman, M. Larsen and Z. Wang, and the exceptional levels to
V. Jones. The states are due to N. Read and E. Rezayi. The attributions are from memory. No novelty
is claimed.
-/

set_option autoImplicit false

noncomputable section

namespace SKEFTHawking.FKLW.SU2kBraid

open Matrix SKEFTHawking.FKLW SKEFTHawking.FKLW.GenericSU2

/-! ## The Hadamard sets are not braid generators -/

private theorem hadamard_phase_pow {t u a b : ℂ} (ht : u * t = 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (a • H_SU_mat) * (b • !![u, 0; 0, t]) * (a • H_SU_mat) =
      (b • !![u, 0; 0, t]) * (a • H_SU_mat) * (b • !![u, 0; 0, t])) : t ^ 4 = -1 := by
  have hs : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  set c : ℂ := Complex.I / (√2 : ℝ) with hc
  have hc0 : c ≠ 0 := div_ne_zero Complex.I_ne_zero hs
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  simp only [H_SU_mat, ← hc, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
    zero_add, zero_mul, mul_neg, neg_mul, neg_neg] at h00 h11
  have e : a * b * b * c * (u * u + t * t) = 0 := by linear_combination h11 - h00
  have e' : u * u + t * t = 0 :=
    (mul_eq_zero.mp e).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hb) hc0)
  linear_combination t ^ 2 * e' - (u * t + 1) * ht

private theorem exp_ne_of_lt {N : ℝ} (hN : 4 < N) :
    Complex.exp (Complex.I * Real.pi / N) ^ 4 ≠ -1 := by
  intro h
  have hN0 : (0 : ℝ) < N := by linarith
  have h1 : Complex.exp (Complex.I * Real.pi / N) ^ 4 =
      Complex.exp (((4 * Real.pi / N : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [h1] at h
  have h2 := congrArg Complex.im h
  rw [Complex.exp_ofReal_mul_I_im] at h2
  simp only [Complex.neg_im, Complex.one_im, neg_zero] at h2
  have h3 : 4 * Real.pi / N < Real.pi := by
    rw [div_lt_iff₀ hN0]
    nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity) h3).ne' h2

/-- **The set named after level 5 is not a pair of braid generators.** No nonzero multiples of the
Hadamard matrix `H_SU_mat` and of `T_RR5_mat = diag (e^{-iπ/14}, e^{iπ/14})` satisfy
`σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂`. -/
theorem hadamard_T_RR5_not_braid {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a • H_SU_mat) * (b • T_RR5_mat) * (a • H_SU_mat) ≠
      (b • T_RR5_mat) * (a • H_SU_mat) * (b • T_RR5_mat) := fun h ↦ by
  refine exp_ne_of_lt (N := 14) (by norm_num) ?_
  have := hadamard_phase_pow (by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]) ha hb h
  exact_mod_cast this

/-- **The set named after level 7 is not a pair of braid generators.** No nonzero multiples of the
Hadamard matrix `H_SU_mat` and of `T_RR7_mat = diag (e^{-iπ/18}, e^{iπ/18})` satisfy
`σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂`. -/
theorem hadamard_T_RR7_not_braid {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a • H_SU_mat) * (b • T_RR7_mat) * (a • H_SU_mat) ≠
      (b • T_RR7_mat) * (a • H_SU_mat) * (b • T_RR7_mat) := fun h ↦ by
  refine exp_ne_of_lt (N := 18) (by norm_num) ?_
  have := hadamard_phase_pow (by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]) ha hb h
  exact_mod_cast this

/-! ## The matrices at level k -/

/-- The loop value `d = 2 cos (π/(k+2))`. -/
def loopValue (k : ℕ) : ℝ := 2 * Real.cos (Real.pi / (k + 2))

/-- The phase `q = e^{iπ/(k+2)}`. -/
def levelPhase (k : ℕ) : ℂ := Complex.exp ((Real.pi / (k + 2) : ℝ) * Complex.I)

/-- The off-diagonal weight `√(d² - 1)`. -/
def offWeight (k : ℕ) : ℝ := √(loopValue k ^ 2 - 1)

/-- The recoupling matrix `F = (1/d) ((1, √(d² - 1)), (√(d² - 1), -1))` of three spin-1/2 anyons of
SU(2) at level `k`. -/
def recoupling (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((loopValue k : ℂ)⁻¹) • !![1, (offWeight k : ℂ); (offWeight k : ℂ), -1]

/-- The first Temperley-Lieb generator `U₁ = diag (d, 0)`. -/
def tlOne (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ := !![(loopValue k : ℂ), 0; 0, 0]

/-- The second Temperley-Lieb generator `U₂ = F U₁ F`. -/
def tlTwo (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ := recoupling k * tlOne k * recoupling k

/-- The first braid generator with determinant one, `s₁ = i (q - U₁)`. It is
`diag (-i e^{-iπ/n}, i e^{iπ/n})`. -/
def braidOne (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (levelPhase k • 1 - tlOne k)

/-- The second braid generator with determinant one, `s₂ = i (q - U₂)`. -/
def braidTwo (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (levelPhase k • 1 - tlTwo k)

private theorem angle_pos (k : ℕ) : 0 < Real.pi / (k + 2) := by positivity

private theorem angle_le {k : ℕ} (hk : 1 ≤ k) : Real.pi / (k + 2) ≤ Real.pi / 3 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)

/-- The loop value is at least `1` for `k ≥ 1`. -/
theorem one_le_loopValue {k : ℕ} (hk : 1 ≤ k) : 1 ≤ loopValue k := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (angle_pos k).le (by linarith [Real.pi_pos])
    (angle_le hk)
  rw [Real.cos_pi_div_three] at h
  rw [loopValue]
  linarith

private theorem loop_ne {k : ℕ} (hk : 1 ≤ k) : (loopValue k : ℂ) ≠ 0 := by
  exact_mod_cast (zero_lt_one.trans_le (one_le_loopValue hk)).ne'

private theorem offWeight_sq {k : ℕ} (hk : 1 ≤ k) :
    (offWeight k : ℂ) ^ 2 = (loopValue k : ℂ) ^ 2 - 1 := by
  have h : offWeight k ^ 2 = loopValue k ^ 2 - 1 :=
    Real.sq_sqrt (by nlinarith [one_le_loopValue hk])
  exact_mod_cast h

private theorem star_phase (k : ℕ) :
    star (levelPhase k) = Complex.exp (-((Real.pi / (k + 2) : ℝ) * Complex.I)) := by
  rw [levelPhase, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg]

private theorem phase_mul_star (k : ℕ) : levelPhase k * star (levelPhase k) = 1 := by
  rw [star_phase, levelPhase, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private theorem phase_add_star (k : ℕ) :
    levelPhase k + star (levelPhase k) = loopValue k := by
  rw [star_phase, levelPhase, loopValue, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf

private theorem phase_sq (k : ℕ) :
    levelPhase k ^ 2 = loopValue k * levelPhase k - 1 := by
  linear_combination levelPhase k * phase_add_star k - phase_mul_star k

/-- The recoupling matrix is an involution. -/
theorem recoupling_mul_self {k : ℕ} (hk : 1 ≤ k) : recoupling k * recoupling k = 1 := by
  have hd := loop_ne hk
  have hw := offWeight_sq hk
  ext i j
  fin_cases i <;> fin_cases j <;> simp [recoupling] <;> field_simp <;>
    first | linear_combination hw | ring

private theorem tlTwo_eq {k : ℕ} (hk : 1 ≤ k) :
    tlTwo k = ((loopValue k : ℂ)⁻¹) •
      !![1, (offWeight k : ℂ); (offWeight k : ℂ), (offWeight k : ℂ) ^ 2] := by
  have hd := loop_ne hk
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tlTwo, recoupling, tlOne] <;> field_simp

private theorem tlOne_sq (k : ℕ) : tlOne k * tlOne k = (loopValue k : ℂ) • tlOne k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tlOne]

private theorem tlTwo_sq {k : ℕ} (hk : 1 ≤ k) :
    tlTwo k * tlTwo k = (loopValue k : ℂ) • tlTwo k := by
  have h : tlTwo k * tlTwo k =
      recoupling k * (tlOne k * (recoupling k * recoupling k) * tlOne k) * recoupling k := by
    simp only [tlTwo, Matrix.mul_assoc]
  rw [h, recoupling_mul_self hk, mul_one, tlOne_sq, mul_smul_comm, smul_mul_assoc, tlTwo]

private theorem tl_one_two_one {k : ℕ} (hk : 1 ≤ k) :
    tlOne k * tlTwo k * tlOne k = tlOne k := by
  rw [tlTwo_eq hk]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tlOne]

private theorem tl_two_one_two {k : ℕ} (hk : 1 ≤ k) :
    tlTwo k * tlOne k * tlTwo k = tlTwo k := by
  have hd := loop_ne hk
  rw [tlTwo_eq hk]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tlOne] <;> field_simp

private theorem braid_of_tl {U V : Matrix (Fin 2) (Fin 2) ℂ} {d q : ℂ} (hU : U * U = d • U)
    (hV : V * V = d • V) (hUV : U * V * U = U) (hVU : V * U * V = V) (hq : q ^ 2 = d * q - 1) :
    (Complex.I • (q • 1 - U)) * (Complex.I • (q • 1 - V)) * (Complex.I • (q • 1 - U)) =
      (Complex.I • (q • 1 - V)) * (Complex.I • (q • 1 - U)) * (Complex.I • (q • 1 - V)) := by
  have key (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : A * A = d • A) (hAB : A * B * A = A) :
      (q • 1 - A) * (q • 1 - B) * (q • 1 - A) =
        q ^ 3 • (1 : Matrix (Fin 2) (Fin 2) ℂ) - q ^ 2 • (A + B) + q • (A * B + B * A) -
          (q ^ 2 - d * q + 1) • A := by
    have e : (q • 1 - A) * (q • 1 - B) * (q • 1 - A) =
        q ^ 3 • (1 : Matrix (Fin 2) (Fin 2) ℂ) - q ^ 2 • (A + B + A) +
          q • (A * B + B * A + A * A) - A * B * A := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [e, hA, hAB]
    module
  have hz : q ^ 2 - d * q + 1 = 0 := by rw [hq]; ring
  simp only [smul_mul_assoc, mul_smul_comm]
  rw [key U V hU hUV, key V U hV hVU, hz, zero_smul, zero_smul, add_comm U V,
    add_comm (U * V) (V * U)]

/-- **The braid relation** `s₁ s₂ s₁ = s₂ s₁ s₂`. -/
theorem braid_relation {k : ℕ} (hk : 1 ≤ k) :
    braidOne k * braidTwo k * braidOne k = braidTwo k * braidOne k * braidTwo k :=
  braid_of_tl (tlOne_sq k) (tlTwo_sq hk) (tl_one_two_one hk) (tl_two_one_two hk) (phase_sq k)

/-- The second generator is the first one in the recoupled basis. -/
theorem braidTwo_eq_recoupling {k : ℕ} (hk : 1 ≤ k) :
    braidTwo k = recoupling k * braidOne k * recoupling k := by
  rw [braidTwo, braidOne, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, mul_one,
    smul_mul_assoc, recoupling_mul_self hk, tlTwo]

/-- **The bracket form.** With `A = i e^{iπ/(2n)}`, `n = k + 2`, one has `d = -A² - A⁻²`, and
`i (q - U) = e^{iπ/(2n)} (A + A⁻¹ U)` for every matrix `U`. So `s₁` and `s₂` are the generators of
the Kauffman bracket times one common phase. -/
theorem braid_kauffman_form (k : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    let μ := Complex.exp ((Real.pi / (2 * (k + 2)) : ℝ) * Complex.I)
    let A := Complex.I * μ
    (loopValue k : ℂ) = -A ^ 2 - A⁻¹ ^ 2 ∧
      Complex.I • (levelPhase k • 1 - U) = μ • (A • 1 + A⁻¹ • U) := by
  intro μ A
  have hμ : μ ≠ 0 := Complex.exp_ne_zero _
  have hq : μ ^ 2 = levelPhase k := by
    rw [← Complex.exp_natCast_mul, levelPhase]
    congr 1
    push_cast
    field_simp
  have hI := Complex.I_sq
  have hAi : A⁻¹ = -Complex.I * μ⁻¹ := by rw [mul_inv, Complex.inv_I]
  have hs : μ⁻¹ ^ 2 = star (levelPhase k) := by
    rw [inv_pow, hq]
    exact inv_eq_of_mul_eq_one_right (phase_mul_star k)
  constructor
  · rw [← phase_add_star, ← hs, ← hq, hAi, show A = Complex.I * μ from rfl]
    linear_combination (μ ^ 2 + μ⁻¹ ^ 2) * hI
  · rw [hAi, ← hq, smul_add, smul_smul, smul_smul, smul_sub, smul_smul]
    rw [show μ * (-Complex.I * μ⁻¹) = -Complex.I by field_simp,
      show μ * A = Complex.I * μ ^ 2 by ring]
    module

private theorem star_tlOne (k : ℕ) : star (tlOne k) = tlOne k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tlOne, Matrix.star_apply]

private theorem star_tlTwo {k : ℕ} (hk : 1 ≤ k) : star (tlTwo k) = tlTwo k := by
  rw [tlTwo_eq hk]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]

private theorem star_braid {k : ℕ} {U : Matrix (Fin 2) (Fin 2) ℂ} (hs : star U = U) :
    star (Complex.I • (levelPhase k • 1 - U)) =
      (-Complex.I) • (star (levelPhase k) • 1 - U) := by
  rw [star_smul, star_sub, star_smul, star_one, hs]
  simp

private theorem braid_unitary {k : ℕ} {U : Matrix (Fin 2) (Fin 2) ℂ} (hs : star U = U)
    (hU : U * U = (loopValue k : ℂ) • U) :
    Complex.I • (levelPhase k • 1 - U) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_braid hs, smul_mul_smul_comm]
  have e : (levelPhase k • 1 - U) * (star (levelPhase k) • 1 - U) =
      (levelPhase k * star (levelPhase k)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (levelPhase k + star (levelPhase k)) • U + U * U := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  rw [e, phase_mul_star, phase_add_star, hU, sub_add_cancel, mul_neg, Complex.I_mul_I, neg_neg,
    one_smul, one_smul]

private theorem det_braidOne (k : ℕ) : (braidOne k).det = 1 := by
  rw [braidOne, Matrix.det_fin_two]
  simp only [tlOne, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.one_apply_eq,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_ne zero_ne_one,
    Matrix.one_apply_ne one_ne_zero, mul_one, mul_zero, sub_zero]
  linear_combination (levelPhase k ^ 2 - loopValue k * levelPhase k) * Complex.I_sq - phase_sq k

private theorem det_braidTwo {k : ℕ} (hk : 1 ≤ k) : (braidTwo k).det = 1 := by
  rw [braidTwo_eq_recoupling hk, Matrix.det_mul, Matrix.det_mul, det_braidOne, mul_one,
    ← Matrix.det_mul, recoupling_mul_self hk, Matrix.det_one]

/-- The first generator as an element of `SU(2)`. -/
def braidOneSU (k : ℕ) : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨braidOne k, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨braid_unitary (star_tlOne k) (tlOne_sq k), det_braidOne k⟩⟩

/-- The second generator as an element of `SU(2)`, for `k ≥ 1`. -/
def braidTwoSU (k : ℕ) (hk : 1 ≤ k) : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨braidTwo k, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨braid_unitary (star_tlTwo hk) (tlTwo_sq hk), det_braidTwo hk⟩⟩

/-- **The representation of the braid group on three strands** on the two-dimensional space of SU(2)
at level `k`, scaled into `SU(2)`. -/
def braidRep (k : ℕ) (hk : 1 ≤ k) : BraidGroup 3 →* Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  braidGroup3HomFromPair (braidOneSU k) (braidTwoSU k hk) (Subtype.ext (braid_relation hk))

/-! ## The Hadamard matrix is the recoupling matrix only at level 2 -/

/-- At level 2 the recoupling matrix times `i` is the Hadamard matrix `H_SU_mat`. -/
theorem I_smul_recoupling_two : Complex.I • recoupling 2 = H_SU_mat := by
  have hd : loopValue 2 = √2 := by
    rw [loopValue, show Real.pi / ((2 : ℕ) + 2) = Real.pi / 4 by norm_num, Real.cos_pi_div_four]
    ring
  have hw : offWeight 2 = 1 := by
    rw [offWeight, hd, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [recoupling, hd, hw, H_SU_mat, smul_smul, Complex.ofReal_one, div_eq_mul_inv]

/-- **No other level has the Hadamard matrix**: if a multiple of the recoupling matrix at level
`k ≥ 1` is `H_SU_mat`, then `k = 2`. -/
theorem level_eq_two_of_smul_recoupling {k : ℕ} (hk : 1 ≤ k) {c : ℂ}
    (h : c • recoupling k = H_SU_mat) : k = 2 := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp only [recoupling, H_SU_mat, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h00 h01
  have hs : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hc0 : c * (loopValue k : ℂ)⁻¹ ≠ 0 := by
    rw [h00]
    exact div_ne_zero Complex.I_ne_zero hs
  have hw : (offWeight k : ℂ) = 1 := by
    refine mul_left_cancel₀ hc0 ?_
    linear_combination h01 - h00
  have h2 : loopValue k ^ 2 = 2 := by
    have := offWeight_sq hk
    rw [hw] at this
    have h' : (loopValue k : ℂ) ^ 2 = 2 := by linear_combination -this
    exact_mod_cast h'
  have h3 : Real.cos (2 * (Real.pi / (k + 2))) = Real.cos (Real.pi / 2) := by
    rw [Real.cos_two_mul, Real.cos_pi_div_two]
    rw [loopValue] at h2
    linarith
  have h4 := angle_le hk
  have h5 := angle_pos k
  have h6 := Real.injOn_cos (show 2 * (Real.pi / (k + 2)) ∈ Set.Icc 0 Real.pi from
    ⟨by linarith, by linarith [Real.pi_pos]⟩) (show Real.pi / 2 ∈ Set.Icc 0 Real.pi from
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) h3
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp at h6
  have h7 : (k : ℝ) = 2 := by linarith
  exact_mod_cast h7

/-! ## The order of `s₁ s₂⁻¹` -/

private theorem coe_inv_eq_star (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (g⁻¹).val = star g.val := by
  rw [← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star]

/-- **The trace identity** `tr (s₁ s₂⁻¹) = 3 - d² = 1 - 2 cos (2π/(k+2))`. -/
theorem trace_braid_mul_inv {k : ℕ} (hk : 1 ≤ k) :
    (braidOneSU k * (braidTwoSU k hk)⁻¹).val.trace =
      ((1 - 2 * Real.cos (2 * Real.pi / (k + 2)) : ℝ) : ℂ) := by
  have h1 : (braidOneSU k * (braidTwoSU k hk)⁻¹).val = braidOne k * star (braidTwo k) := by
    rw [← show (braidTwoSU k hk).val = braidTwo k from rfl, ← coe_inv_eq_star]
    rfl
  have h2 : Real.cos (2 * Real.pi / (k + 2)) = loopValue k ^ 2 / 2 - 1 := by
    rw [mul_div_assoc, Real.cos_two_mul, loopValue]
    ring
  have hd := loop_ne hk
  have hw := offWeight_sq hk
  rw [h1, h2, braidTwo, star_braid (star_tlTwo hk), braidOne, smul_mul_smul_comm, tlTwo_eq hk,
    mul_neg, Complex.I_mul_I, neg_neg, one_smul, Matrix.trace_fin_two]
  simp only [tlOne, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, Matrix.one_apply_eq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero, mul_one, mul_zero, sub_zero,
    zero_sub, zero_mul, add_zero, zero_add]
  have hi : (loopValue k : ℂ) * (loopValue k : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hd
  push_cast
  rw [hw]
  linear_combination 2 * phase_mul_star k - (loopValue k : ℂ) * phase_add_star k +
    (1 - levelPhase k * loopValue k) * hi

private theorem exists_root_of_isOfFinOrder {g : Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (hg : IsOfFinOrder g) :
    ∃ N : ℕ, 0 < N ∧ ∃ η : ℂ, η ^ N = 1 ∧ g.val.trace = η + η⁻¹ := by
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (g.val.trace ^ 2 - 4)
  set η : ℂ := (g.val.trace + s) / 2 with hη
  have hq : η ^ 2 - g.val.trace * η + 1 = 0 := by rw [hη]; linear_combination -hs / 4
  have hdet : g.val.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
  have hz : (g.val - η • 1).det = 0 := by
    rw [Matrix.det_fin_two] at hdet ⊢
    rw [Matrix.trace_fin_two] at hq
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero, mul_one, mul_zero,
      sub_zero]
    linear_combination hq + hdet
  obtain ⟨v, hv, hgv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hev : g.val *ᵥ v = η • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hgv
    exact hgv
  by_contra! hcon
  refine not_finOrder_of_eigenvalue_not_rootOfUnity g v hv η hev (fun N hN h1 ↦ ?_) hg
  refine hcon N hN η h1 ?_
  have h0 : η ≠ 0 := fun h ↦ by rw [h] at hq; norm_num at hq
  field_simp
  linear_combination -hq

/-- Every residue coprime to `n` lifts to one coprime to a multiple `M` of `n`. -/
private theorem exists_coprime_lift {n M j : ℕ} (hM : 0 < M) (hd : n ∣ M) (hj : j.Coprime n) :
    ∃ a : ℕ, a.Coprime M ∧ a ≡ j [MOD n] := by
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨x, hx⟩ := ZMod.unitsMap_surjective hd (ZMod.unitOfCoprime j hj)
  refine ⟨(x : ZMod M).val, ZMod.val_coe_unit_coprime x, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  have h1 := congrArg Units.val hx
  rw [ZMod.coe_unitOfCoprime, ZMod.unitsMap_val] at h1
  rw [← h1, ZMod.natCast_val]

/-- A rational polynomial relation of a primitive root of unity holds for its coprime powers. -/
private theorem aeval_pow_of_coprime {M : ℕ} (hM : 0 < M) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ M)
    {a : ℕ} (ha : a.Coprime M) {P : Polynomial ℚ} (h : Polynomial.aeval ξ P = 0) :
    Polynomial.aeval (ξ ^ a) P = 0 := by
  have hdvd : minpoly ℚ (ξ ^ a) ∣ P := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat (hξ.pow_of_coprime a ha) hM,
      Polynomial.cyclotomic_eq_minpoly_rat hξ hM]
    exact minpoly.dvd ℚ ξ h
  exact minpoly.dvd_iff.mp hdvd

/-- The polynomial `xy - x²y - y - xy² - x` at `x = X^u`, `y = X^v`. -/
private def relationPoly (u v : ℕ) : Polynomial ℚ :=
  Polynomial.X ^ u * Polynomial.X ^ v - (Polynomial.X ^ u) ^ 2 * Polynomial.X ^ v -
    Polynomial.X ^ v - Polynomial.X ^ u * (Polynomial.X ^ v) ^ 2 - Polynomial.X ^ u

private theorem aeval_relationPoly (u v : ℕ) (z : ℂ) : Polynomial.aeval z (relationPoly u v) =
    z ^ u * z ^ v - (z ^ u) ^ 2 * z ^ v - z ^ v - z ^ u * (z ^ v) ^ 2 - z ^ u := by
  simp [relationPoly]

private theorem relation_iff {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    1 - x - x⁻¹ = y + y⁻¹ ↔ x * y - x ^ 2 * y - y - x * y ^ 2 - x = 0 := by
  have e : x * y - x ^ 2 * y - y - x * y ^ 2 - x = (1 - x - x⁻¹ - (y + y⁻¹)) * (x * y) := by
    field_simp
    ring
  rw [e, mul_eq_zero, sub_eq_zero (a := 1 - x - x⁻¹)]
  exact ⟨Or.inl, fun h ↦ h.resolve_right (mul_ne_zero hx hy)⟩

private theorem pow_eq_of_modEq {n a j : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (h : a ≡ j [MOD n]) : ζ ^ a = ζ ^ j := by
  rw [pow_eq_pow_mod a hζ.pow_eq_one, show a % n = j % n from h, ← pow_eq_pow_mod j hζ.pow_eq_one]

private theorem conj_relation_aux {M : ℕ} (hM : 0 < M) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ M)
    {u v a : ℕ} (ha : a.Coprime M) (h : 1 - ξ ^ u - (ξ ^ u)⁻¹ = ξ ^ v + (ξ ^ v)⁻¹) :
    1 - (ξ ^ u) ^ a - ((ξ ^ u) ^ a)⁻¹ = (ξ ^ v) ^ a + ((ξ ^ v) ^ a)⁻¹ := by
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hM.ne'
  have h0 : Polynomial.aeval ξ (relationPoly u v) = 0 :=
    (aeval_relationPoly u v ξ).trans
      ((relation_iff (pow_ne_zero u hξ0) (pow_ne_zero v hξ0)).mp h)
  have h1 := (aeval_relationPoly u v (ξ ^ a)).symm.trans (aeval_pow_of_coprime hM hξ ha h0)
  rw [pow_right_comm ξ a u, pow_right_comm ξ a v] at h1
  exact (relation_iff (pow_ne_zero a (pow_ne_zero u hξ0))
    (pow_ne_zero a (pow_ne_zero v hξ0))).mpr h1

/-- A relation `1 - ζ - ζ⁻¹ = η + η⁻¹` between roots of unity is kept by the Galois group. -/
private theorem conj_relation {n N : ℕ} (hn : 0 < n) (hN : 0 < N) {ζ η : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (hη : η ^ N = 1) (h : 1 - ζ - ζ⁻¹ = η + η⁻¹) {j : ℕ}
    (hj : j.Coprime n) :
    ∃ a : ℕ, 1 - ζ ^ j - (ζ ^ j)⁻¹ = η ^ a + (η ^ a)⁻¹ := by
  obtain ⟨M, hMd⟩ : ∃ M, M = n * N := ⟨_, rfl⟩
  have hM : 0 < M := hMd ▸ Nat.mul_pos hn hN
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂ, IsPrimitiveRoot ξ M := ⟨_, Complex.isPrimitiveRoot_exp M hM.ne'⟩
  obtain ⟨u, -, hu⟩ := hξ.eq_pow_of_pow_eq_one
    (show ζ ^ M = 1 by rw [hMd, pow_mul, hζ.pow_eq_one, one_pow])
  obtain ⟨v, -, hv⟩ := hξ.eq_pow_of_pow_eq_one
    (show η ^ M = 1 by rw [hMd, mul_comm, pow_mul, hη, one_pow])
  obtain ⟨a, hac, haj⟩ := exists_coprime_lift hM (Dvd.intro N hMd.symm) hj
  have hζa : ζ ^ a = ζ ^ j := pow_eq_of_modEq hζ haj
  refine ⟨a, ?_⟩
  rw [← hζa, ← hu, ← hv]
  rw [← hu, ← hv] at h
  exact conj_relation_aux hM hξ hac h

private theorem two_re_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : z + z⁻¹ = ((2 * z.re : ℝ) : ℂ) := by
  rw [Complex.inv_eq_conj hz, Complex.add_conj]

private theorem not_finOrder_of_cos_lt {k : ℕ} (hk : 1 ≤ k) {j : ℕ} (hj : j.Coprime (k + 2))
    (hc : Real.cos (2 * Real.pi * j / (k + 2)) < -1 / 2) :
    ¬ IsOfFinOrder (braidOneSU k * (braidTwoSU k hk)⁻¹) := by
  intro hg
  obtain ⟨N, hN, η, hη, ht⟩ := exists_root_of_isOfFinOrder hg
  rw [trace_braid_mul_inv hk] at ht
  have hζ := Complex.isPrimitiveRoot_exp (k + 2) (by omega)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (k + 2 : ℕ)) with hζd
  have hζj (i : ℕ) : ζ ^ i = Complex.exp ((2 * Real.pi * i / (k + 2) : ℝ) * Complex.I) := by
    rw [hζd, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hre (i : ℕ) : ζ ^ i + (ζ ^ i)⁻¹ =
      ((2 * Real.cos (2 * Real.pi * i / (k + 2)) : ℝ) : ℂ) := by
    rw [hζj, two_re_of_norm_one (Complex.norm_exp_ofReal_mul_I _), Complex.exp_ofReal_mul_I_re]
  have h1 := hre 1
  rw [pow_one, Nat.cast_one, mul_one] at h1
  have hrel : 1 - ζ - ζ⁻¹ = η + η⁻¹ := by
    rw [← ht]
    push_cast at h1 ⊢
    linear_combination -h1
  obtain ⟨a, ha⟩ := conj_relation (by omega) hN hζ hη hrel hj
  have hηn : ‖η ^ a‖ = 1 := by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hη hN.ne', one_pow]
  rw [two_re_of_norm_one hηn, show 1 - ζ ^ j - (ζ ^ j)⁻¹ = 1 - (ζ ^ j + (ζ ^ j)⁻¹) by ring,
    hre j] at ha
  have hr : 1 - 2 * Real.cos (2 * Real.pi * j / (k + 2)) = 2 * (η ^ a).re := by exact_mod_cast ha
  have := (Complex.re_le_norm (η ^ a)).trans hηn.le
  linarith

private theorem cos_lt_of_small {x : ℝ} (h0 : 0 ≤ x) (h1 : x < Real.pi / 3) :
    Real.cos (Real.pi - x) < -1 / 2 := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h1
  rw [Real.cos_pi_div_three] at this
  rw [Real.cos_pi_sub]
  linarith

/-- For `n ≥ 5` other than `6` and `10` there is a `j` coprime to `n` with
`cos (2πj/n) < -1/2`. -/
private theorem exists_coprime_cos_lt {n : ℕ} (hn : 5 ≤ n) (h6 : n ≠ 6) (h10 : n ≠ 10) :
    ∃ j : ℕ, j.Coprime n ∧ Real.cos (2 * Real.pi * j / n) < -1 / 2 := by
  have hp := Real.pi_pos
  have small {c : ℝ} {m : ℕ} (hc : 0 ≤ c) (hm : 3 * c < m) (hm0 : 0 < m) :
      c * Real.pi / m < Real.pi / 3 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm0
    rw [div_lt_div_iff₀ this (by norm_num)]
    nlinarith
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases Nat.even_or_odd' m with ⟨p, rfl | rfl⟩
    · obtain ⟨p, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
      refine ⟨2 * p + 1, Nat.isCoprime_iff_coprime.mp ⟨1 + 2 * p, -p, by push_cast; ring⟩, ?_⟩
      have hx := small (c := 2) (m := 2 * (2 * (p + 1))) (by norm_num)
        (by have : 1 ≤ p := by omega
            have : (1 : ℝ) ≤ p := by exact_mod_cast this
            push_cast; linarith) (by omega)
      convert cos_lt_of_small (by positivity) hx using 2
      push_cast
      field_simp
      ring
    · obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
      refine ⟨2 * r + 1, Nat.isCoprime_iff_coprime.mp
        ⟨2 * r + 1 + 2 * (r ^ 2 + r), -(r ^ 2 + r), by push_cast; ring⟩, ?_⟩
      have hx := small (c := 4) (m := 2 * (2 * (r + 1) + 1)) (by norm_num)
        (by have : 2 ≤ r := by omega
            have : (2 : ℝ) ≤ r := by exact_mod_cast this
            push_cast; linarith) (by omega)
      convert cos_lt_of_small (by positivity) hx using 2
      push_cast
      field_simp
      ring
  · refine ⟨m, Nat.isCoprime_iff_coprime.mp ⟨-2, 1, by push_cast; ring⟩, ?_⟩
    have hx := small (c := 1) (m := 2 * m + 1) (by norm_num)
      (by have : 2 ≤ m := by omega
          have : (2 : ℝ) ≤ m := by exact_mod_cast this
          push_cast; linarith) (by omega)
    convert cos_lt_of_small (by positivity) hx using 2
    push_cast
    field_simp
    ring

/-- **Infinite order.** For every level `k ≥ 3` other than `4` and `8` the element `s₁ s₂⁻¹` has
infinite order. -/
theorem braid_mul_inv_not_isOfFinOrder {k : ℕ} (hk : 3 ≤ k) (h4 : k ≠ 4) (h8 : k ≠ 8) :
    ¬ IsOfFinOrder (braidOneSU k * (braidTwoSU k (by omega))⁻¹) := by
  obtain ⟨j, hj, hc⟩ := exists_coprime_cos_lt (n := k + 2) (by omega) (by omega) (by omega)
  exact not_finOrder_of_cos_lt (by omega) hj (by exact_mod_cast hc)

private theorem sq_eq_of_trace (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) {t : ℂ}
    (ht : g.val.trace = t) : g.val ^ 2 = t • g.val - 1 := by
  have hdet : g.val.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at ht
  subst ht
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination -hdet | ring

private theorem isOfFinOrder_of_trace {g : Matrix.specialUnitaryGroup (Fin 2) ℂ} {t : ℂ}
    (ht : g.val.trace = t) (h : t = 1 ∨ t = 0 ∨ t ^ 2 = t + 1) : IsOfFinOrder g := by
  have h2 := sq_eq_of_trace g ht
  have h3 : g.val ^ 3 = (t ^ 2 - 1) • g.val - t • 1 := by
    rw [pow_succ, h2, sub_mul, smul_mul_assoc, ← sq, h2, one_mul]; module
  have key {m : ℕ} (hm : 0 < m) (e : g.val ^ m = (-1 : ℂ) • 1) : IsOfFinOrder g := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * m, by omega, Subtype.ext ?_⟩
    change g.val ^ (2 * m) = 1
    rw [mul_comm, pow_mul, e, sq, smul_mul_smul_comm, one_mul, neg_one_mul, neg_neg, one_smul]
  rcases h with rfl | rfl | h
  · refine key (m := 3) (by norm_num) ?_
    rw [h3]; module
  · refine key (m := 2) (by norm_num) ?_
    rw [h2]; module
  · refine key (m := 5) (by norm_num) ?_
    have h4 : g.val ^ 4 = (t ^ 3 - 2 * t) • g.val - (t ^ 2 - 1) • 1 := by
      rw [pow_succ, h3, sub_mul, smul_mul_assoc, ← sq, h2, smul_mul_assoc, one_mul]; module
    have h5 : g.val ^ 5 = (t ^ 4 - 3 * t ^ 2 + 1) • g.val - (t ^ 3 - 2 * t) • 1 := by
      rw [pow_succ, h4, sub_mul, smul_mul_assoc, ← sq, h2, smul_mul_assoc, one_mul]; module
    rw [h5, show t ^ 4 - 3 * t ^ 2 + 1 = 0 by linear_combination (t ^ 2 + t - 1) * h,
      show t ^ 3 - 2 * t = 1 by linear_combination (t + 1) * h]
    module

/-- **The exceptional levels of this element.** For `k ≥ 2` the element `s₁ s₂⁻¹` has finite order
exactly for `k = 2`, `k = 4` and `k = 8`. -/
theorem isOfFinOrder_braid_mul_inv_iff {k : ℕ} (hk : 2 ≤ k) :
    IsOfFinOrder (braidOneSU k * (braidTwoSU k (by omega))⁻¹) ↔ k = 2 ∨ k = 4 ∨ k = 8 := by
  constructor
  · intro h
    by_contra! hc
    exact braid_mul_inv_not_isOfFinOrder (by omega) hc.2.1 hc.2.2 h
  · intro h
    refine isOfFinOrder_of_trace (trace_braid_mul_inv (by omega)) ?_
    rcases h with rfl | rfl | rfl
    · left
      rw [show 2 * Real.pi / ((2 : ℕ) + 2) = Real.pi / 2 by push_cast; ring, Real.cos_pi_div_two]
      norm_num
    · right; left
      rw [show 2 * Real.pi / ((4 : ℕ) + 2) = Real.pi / 3 by push_cast; ring,
        Real.cos_pi_div_three]
      norm_num
    · right; right
      rw [show 2 * Real.pi / ((8 : ℕ) + 2) = Real.pi / 5 by push_cast; ring, Real.cos_pi_div_five]
      have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
      have : (1 - 2 * ((1 + √5) / 4)) ^ 2 = 1 - 2 * ((1 + √5) / 4) + 1 := by nlinarith
      exact_mod_cast this

/-! ## Density -/

private theorem commute_of_commute {X a b : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ SU2LieAlgebra.tracelessSkewHermitian (Fin 2)) (h0 : X ≠ 0) (ha : a * X = X * a)
    (hb : b * X = X * b) : a * b = b * a := by
  obtain ⟨-, h11, h10⟩ := SU2LieAlgebra.tracelessSkewHermitian_entries hX
  have e (c : Matrix (Fin 2) (Fin 2) ℂ) (hc : c * X = X * c) :
      c 0 1 * X 1 0 = X 0 1 * c 1 0 ∧ (c 0 0 - c 1 1) * X 0 1 = 2 * X 0 0 * c 0 1 ∧
        (c 0 0 - c 1 1) * X 1 0 = 2 * X 0 0 * c 1 0 := by
    have h1 := congrFun (congrFun hc 0) 0
    have h2 := congrFun (congrFun hc 0) 1
    have h3 := congrFun (congrFun hc 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h11] at h1 h2 h3
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination -h3⟩
  obtain ⟨a1, a2, a3⟩ := e a ha
  obtain ⟨b1, b2, b3⟩ := e b hb
  have hcross : a 0 1 * b 1 0 = b 0 1 * a 1 0 ∧
      (a 0 0 - a 1 1) * b 0 1 = (b 0 0 - b 1 1) * a 0 1 ∧
        (a 0 0 - a 1 1) * b 1 0 = (b 0 0 - b 1 1) * a 1 0 := by
    by_cases hq : X 0 1 = 0
    · have hr : X 1 0 = 0 := by rw [h10, hq]; simp
      have hp : X 0 0 ≠ 0 := fun hp ↦ h0 (by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hp, hq, hr, h11])
      have h2p : 2 * X 0 0 ≠ 0 := mul_ne_zero two_ne_zero hp
      rw [hq, mul_zero] at a2 b2
      rw [hr, mul_zero] at a3 b3
      have t1 := (mul_eq_zero.mp a2.symm).resolve_left h2p
      have t2 := (mul_eq_zero.mp a3.symm).resolve_left h2p
      have t3 := (mul_eq_zero.mp b2.symm).resolve_left h2p
      have t4 := (mul_eq_zero.mp b3.symm).resolve_left h2p
      simp [t1, t2, t3, t4]
    · have c1 : a 0 1 * b 1 0 = b 0 1 * a 1 0 :=
        mul_left_cancel₀ hq (by linear_combination b 0 1 * a1 - a 0 1 * b1)
      refine ⟨c1, mul_left_cancel₀ hq ?_, mul_left_cancel₀ hq ?_⟩
      · linear_combination b 0 1 * a2 - a 0 1 * b2
      · linear_combination b 1 0 * a2 - a 1 0 * b2 + 2 * X 0 0 * c1
  obtain ⟨c1, c2, c3⟩ := hcross
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · linear_combination c1
  · linear_combination c2
  · linear_combination -c3
  · linear_combination -c1

private theorem trace_eq_zero_of_anticommute {X a : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ SU2LieAlgebra.tracelessSkewHermitian (Fin 2)) (h0 : X ≠ 0)
    (ha : a * X = -(X * a)) : a.trace = 0 := by
  obtain ⟨-, h11, -⟩ := SU2LieAlgebra.tracelessSkewHermitian_entries hX
  have h1 := congrFun (congrFun ha 0) 0
  have h2 := congrFun (congrFun ha 0) 1
  have h3 := congrFun (congrFun ha 1) 0
  have h4 := congrFun (congrFun ha 1) 1
  simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, h11] at h1 h2 h3 h4
  rw [Matrix.trace_fin_two]
  by_contra ht
  have z (c : ℂ) (hc : c * (a 0 0 + a 1 1) = 0) : c = 0 := (mul_eq_zero.mp hc).resolve_right ht
  have e1 : X 0 0 = 0 := z _ (by linear_combination (h1 - h4) / 2)
  have e2 : X 0 1 = 0 := z _ (by linear_combination h2)
  have e3 : X 1 0 = 0 := z _ (by linear_combination h3)
  exact h0 (by ext i j; fin_cases i <;> fin_cases j <;> simp [e1, e2, e3, h11])

/-- **A criterion for density.** An infinite closed subgroup of `SU(2)` that has two elements which
do not commute and whose traces are not zero is the whole group. -/
theorem eq_top_of_not_commute {H : Subgroup (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    (hc : IsClosed (H : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ)))
    (hi : (H : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ)).Infinite)
    {a b : Matrix.specialUnitaryGroup (Fin 2) ℂ} (ha : a ∈ H) (hb : b ∈ H)
    (hta : a.val.trace ≠ 0) (htb : b.val.trace ≠ 0) (hab : a * b ≠ b * a) : H = ⊤ := by
  obtain ⟨X, hX, hX0, hf⟩ :=
    OneParameterSubgroupSU2.vonNeumann_assemble_explicit_X_unconditional H hc
      (one_accPt_of_infinite_closed_subgroup H hc hi)
  obtain ⟨g, hg, hgc, hga⟩ : ∃ g ∈ H, g.val * X ≠ X * g.val ∧ g.val * X ≠ -(X * g.val) := by
    by_cases h : a.val * X = X * a.val
    · refine ⟨b, hb, fun h' ↦ hab (Subtype.ext (commute_of_commute hX hX0 h h')), fun h' ↦ ?_⟩
      exact htb (trace_eq_zero_of_anticommute hX hX0 h')
    · exact ⟨a, ha, h, fun h' ↦ hta (trace_eq_zero_of_anticommute hX hX0 h')⟩
  have hgu : g.val ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.specialUnitaryGroup_le_unitaryGroup g.property
  refine CartanFinalStep_SU2_v4_holds H hc ⟨X, g.val * X * star g.val, hX,
    SU2LieAlgebra.tracelessSkewHermitian_unitary_conj hX hgu, hf, fun t ↦ ?_,
    OneParameterSubgroupSU2.ts_Ad_LI_of_not_commute_anticommute hX hX0 hgu hgc hga⟩
  obtain ⟨M, hM, hMv⟩ := hf t
  refine ⟨g * M * g⁻¹, H.mul_mem (H.mul_mem hg hM) (H.inv_mem hg), ?_⟩
  change g.val * M.val * (g⁻¹).val = _
  rw [coe_inv_eq_star, hMv, ← OneParameterSubgroupSU2.expAmbient_unitary_conj hgu, mul_smul_comm,
    smul_mul_assoc]

private theorem trace_braidOne (k : ℕ) :
    (braidOne k).trace = ((-2 * Real.sin (Real.pi / (k + 2)) : ℝ) : ℂ) := by
  have h : 2 * levelPhase k - loopValue k = 2 * Complex.I * Real.sin (Real.pi / (k + 2)) := by
    rw [levelPhase, loopValue, Complex.exp_mul_I]
    push_cast
    ring
  rw [braidOne, Matrix.trace_fin_two]
  simp only [tlOne, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.one_apply_eq,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, sub_zero]
  push_cast at h ⊢
  linear_combination Complex.I * h + 2 * Complex.sin (Real.pi / (k + 2)) * Complex.I_sq

private theorem trace_braidOne_ne (k : ℕ) : (braidOne k).trace ≠ 0 := by
  rw [trace_braidOne]
  have h1 : Real.pi / (k + 2) < Real.pi :=
    div_lt_self Real.pi_pos (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)
  have h2 := Real.sin_pos_of_pos_of_lt_pi (angle_pos k) h1
  exact_mod_cast (by linarith : -2 * Real.sin (Real.pi / (k + 2)) < 0).ne

private theorem trace_braidTwo {k : ℕ} (hk : 1 ≤ k) : (braidTwo k).trace = (braidOne k).trace := by
  rw [braidTwo_eq_recoupling hk, Matrix.trace_mul_comm, ← Matrix.mul_assoc, recoupling_mul_self hk,
    one_mul]

/-- **Density at every level `k ≥ 3` except `4` and `8`.** The image of the braid group on three
strands in the two-dimensional representation of SU(2) at level `k`, scaled to determinant one, is
dense in `SU(2)`. This includes `k = 3`, `5` and `7`. -/
theorem denseRange_braidRep {k : ℕ} (hk : 3 ≤ k) (h4 : k ≠ 4) (h8 : k ≠ 8) :
    DenseRange (braidRep k (by omega)) := by
  have hk1 : 1 ≤ k := by omega
  set H := (braidRep k hk1).range.topologicalClosure with hH
  have h1 : braidOneSU k ∈ H := Subgroup.le_topologicalClosure _
    ⟨_, braidGroup3HomFromPair_apply_σ0 _ _ _⟩
  have h2 : braidTwoSU k hk1 ∈ H := Subgroup.le_topologicalClosure _
    ⟨_, braidGroup3HomFromPair_apply_σ1 _ _ _⟩
  have hfin := braid_mul_inv_not_isOfFinOrder hk h4 h8
  have hinf : (H : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ)).Infinite := by
    refine (Set.infinite_range_of_injective
      (injective_pow_iff_not_isOfFinOrder.mpr hfin)).mono ?_
    rintro _ ⟨m, rfl⟩
    exact H.pow_mem (H.mul_mem h1 (H.inv_mem h2)) m
  have hcomm : braidOneSU k * braidTwoSU k hk1 ≠ braidTwoSU k hk1 * braidOneSU k := by
    intro h
    have hb : braidOneSU k * braidTwoSU k hk1 * braidOneSU k =
        braidTwoSU k hk1 * braidOneSU k * braidTwoSU k hk1 := Subtype.ext (braid_relation hk1)
    rw [h] at hb
    have he := mul_left_cancel hb
    exact hfin (by rw [he, mul_inv_cancel]; exact IsOfFinOrder.one)
  have htop : H = ⊤ := eq_top_of_not_commute (Subgroup.isClosed_topologicalClosure _) hinf h1 h2
    (trace_braidOne_ne k) (by
      change (braidTwo k).trace ≠ 0
      rw [trace_braidTwo hk1]
      exact trace_braidOne_ne k) hcomm
  rw [DenseRange, dense_iff_closure_eq, ← MonoidHom.coe_range, ← Subgroup.topologicalClosure_coe,
    ← hH, htop, Subgroup.coe_top]

end SKEFTHawking.FKLW.SU2kBraid
