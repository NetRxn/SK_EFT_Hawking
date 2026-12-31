import SKEFTHawking.SU3k2SMatrix
import SKEFTHawking.SU3kFusion
import SKEFTHawking.SelfDualModularData

/-!
# The modular data of SU(3)₂ is that of Fibonacci times `ℤ/3`

`SU3k2SMatrix.lean` stores `15 · S` and `T` for SU(3)₂ as coefficient vectors over `ℚ(ζ₁₅)`. Here
they are evaluated at `ζ = exp(2πi/15)`, which gives complex matrices `suS` and `suT`. The basis
is, in this order, vacuum, fundamental, antifundamental, sym, sym-bar, adjoint. With the
relabelling

  vacuum `(1, 0)`, fundamental `(τ, 1)`, antifundamental `(τ, 2)`, sym `(1, 2)`, sym-bar `(1, 1)`,
  adjoint `(τ, 0)`

(`relabel`) and `ω = exp(2πi/3)`:

* `S((a,x),(b,y)) = S_Fib(a,b) · ω^(2xy) / √3` (`suS_eq`);
* `T((a,x)) = exp(-2πi c/24) θ(a) η(x)` with `c = 16/5`, `θ = (1, exp(6πi/5))`,
  `η = (1, ω², ω²)` (`suT_eq`). The Fibonacci factor has spin `3/5`: its twist is the complex
  conjugate of `fibTheta`, which has spin `2/5`.

From the two factors:

* `S` is symmetric and `S Sᴴ = 1` (`suS_transpose`, `suS_mul_conjTranspose`);
* `S² = C`, the charge conjugation `su3k2Conj` (`suS_sq`). `C ≠ 1`: the objects are not all
  self-dual, so `SelfDualModularData` does not apply and the Verlinde formula needs the complex
  conjugate;
* the Verlinde sum of `S` is the product of the coefficients of the factors (`suS_verlinde`) and
  equals the declared table `su3k2Fusion`, all 216 entries (`suS_verlinde_table`);
* `(S T)³ = S²` (`suS_mul_suT_pow_three`). The phase `exp(2πi c/8)` is already absorbed in `T`.

**Scope.** These are identities of finite modular data. They are not an equivalence of modular
categories and say nothing about `F`- or `R`-symbols, braid matrices or gates. The multiplication
of `QCyc15` is not used, only the coefficients. The factorization is known (level-rank duality;
Di Francesco, Mathieu and Sénéchal, *Conformal Field Theory*). No novelty is claimed.
-/

open Matrix SKEFTHawking.FibonacciMTC
open scoped Kronecker Real

namespace SKEFTHawking.SU3k2

/-! ### Kronecker products of modular data -/

section Kronecker

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem kronecker_mul_conjTranspose {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : A * Aᴴ = 1)
    (hB : B * Bᴴ = 1) : (A ⊗ₖ B) * (A ⊗ₖ B)ᴴ = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]

/-- If two factors satisfy `(S T)³ = z S²`, so does the product, with the product of the phases. -/
theorem kronecker_modular_rel {A D : Matrix m m ℂ} {B E : Matrix n n ℂ} {a b : ℂ}
    (hA : (A * D) ^ 3 = a • A ^ 2) (hB : (B * E) ^ 3 = b • B ^ 2) :
    ((A ⊗ₖ B) * (D ⊗ₖ E)) ^ 3 = (a * b) • (A ⊗ₖ B) ^ 2 := by
  simp only [pow_succ, pow_zero, one_mul] at hA hB ⊢
  simp only [← Matrix.mul_kronecker_mul, hA, hB, Matrix.smul_kronecker, Matrix.kronecker_smul,
    smul_smul, mul_comm b a]

/-- The Verlinde sum `∑_l S_il S_jl conj(S_kl) / S_0l`, with vacuum label `v`. -/
noncomputable def verlindeSum (S : Matrix m m ℂ) (v i j k : m) : ℂ :=
  ∑ l, S i l * S j l * star (S k l) / S v l

omit [DecidableEq m] [DecidableEq n] in
/-- The Verlinde sum of a product is the product of the Verlinde sums. -/
theorem verlindeSum_kronecker (A : Matrix m m ℂ) (B : Matrix n n ℂ) (v i j k : m × n) :
    verlindeSum (A ⊗ₖ B) v i j k
      = verlindeSum A v.1 i.1 j.1 k.1 * verlindeSum B v.2 i.2 j.2 k.2 := by
  unfold verlindeSum
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.kroneckerMap_apply, star_mul']
  rw [div_mul_div_comm]
  congr 1
  ring

omit [DecidableEq m] [DecidableEq n] in
theorem verlindeSum_submatrix (S : Matrix n n ℂ) (e : m ≃ n) (v i j k : m) :
    verlindeSum (S.submatrix e e) v i j k = verlindeSum S (e v) (e i) (e j) (e k) :=
  e.sum_comp fun l => S (e i) l * S (e j) l * star (S (e k) l) / S (e v) l

end Kronecker

/-! ### The two factors -/

/-- `ω = exp(2πi/3)`. -/
noncomputable def om : ℂ := Complex.exp (2 * π * Complex.I / 3)

theorem om_isPrimitiveRoot : IsPrimitiveRoot om 3 := by
  simpa [om] using Complex.isPrimitiveRoot_exp 3 (by norm_num)

theorem om_pow_three : om ^ 3 = 1 := om_isPrimitiveRoot.pow_eq_one

theorem om_sum : om ^ 2 + om + 1 = 0 := by
  have h := om_isPrimitiveRoot.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  linear_combination h

theorem star_om : star om = om ^ 2 := by
  have h : star om * om = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      om_isPrimitiveRoot.norm'_eq_one (by norm_num)]
    norm_num
  linear_combination om ^ 2 * h - star om * om_pow_three

theorem sqrt3_sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem sqrt3_ne : ((√3 : ℝ) : ℂ) ≠ 0 := by
  intro h; have := sqrt3_sq; rw [h] at this; norm_num at this

/-- The `S`-matrix of the `ℤ/3` factor, `ω^(2xy)/√3`. -/
noncomputable def z3S : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun x y => om ^ (2 * (x : ℕ) * (y : ℕ)) / ((√3 : ℝ) : ℂ)

/-- The twists of the `ℤ/3` factor: spins `0, 2/3, 2/3`. -/
noncomputable def z3Theta : Fin 3 → ℂ := ![1, om ^ 2, om ^ 2]

/-- The fusion rules of the `ℤ/3` factor. -/
def z3Fusion (x y z : Fin 3) : ℕ := if x + y = z then 1 else 0

theorem z3S_transpose : z3Sᵀ = z3S := by
  ext x y
  simp only [z3S, Matrix.transpose_apply, Matrix.of_apply]
  congr 2; ring

/-- The character sum over `ℤ/3`. -/
theorem om_char_sum (k : ℕ) : 1 + om ^ k + om ^ (2 * k) = if k % 3 = 0 then 3 else 0 := by
  have h1 : om ^ k = om ^ (k % 3) := pow_eq_pow_mod k om_pow_three
  have h2 : om ^ (2 * k) = om ^ (k % 3) * om ^ (k % 3) := by rw [mul_comm, pow_mul, pow_two, h1]
  rw [h1, h2]
  have h3 : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have h4 := om_sum
  interval_cases k % 3
  · norm_num
  · simp; linear_combination h4
  · simp; linear_combination h4 + om * om_pow_three

theorem star_z3S (x y : Fin 3) :
    star (z3S x y) = om ^ (4 * (x : ℕ) * (y : ℕ)) / ((√3 : ℝ) : ℂ) := by
  have h : star ((√3 : ℝ) : ℂ) = ((√3 : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [z3S, Matrix.of_apply, star_div₀, star_pow, star_om, h, ← pow_mul]
  congr 2; ring

theorem z3S_mul_conjTranspose : z3S * z3Sᴴ = 1 := by
  ext x y
  have h : (z3S * z3Sᴴ) x y
      = (1 + om ^ (2 * (x : ℕ) + 4 * (y : ℕ)) + om ^ (2 * (2 * (x : ℕ) + 4 * (y : ℕ)))) / 3 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.conjTranspose_apply, star_z3S]
    simp only [z3S, Matrix.of_apply, div_mul_div_comm, ← pow_add, ← pow_two, sqrt3_sq, ← add_div]
    congr 1
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  rw [h, om_char_sum, Matrix.one_apply]
  have h2 : (2 * (x : ℕ) + 4 * (y : ℕ)) % 3 = 0 ↔ x = y := by clear h; revert x y; decide
  simp only [h2]
  split <;> norm_num

theorem z3S_sq (x y : Fin 3) : (z3S * z3S) x y = if x + y = 0 then 1 else 0 := by
  have h : (z3S * z3S) x y
      = (1 + om ^ (2 * (x : ℕ) + 2 * (y : ℕ)) + om ^ (2 * (2 * (x : ℕ) + 2 * (y : ℕ)))) / 3 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [z3S, Matrix.of_apply, div_mul_div_comm, ← pow_add, ← pow_two, sqrt3_sq, ← add_div]
    congr 1
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  rw [h, om_char_sum]
  have h2 : (2 * (x : ℕ) + 2 * (y : ℕ)) % 3 = 0 ↔ x + y = 0 := by clear h; revert x y; decide
  simp only [h2]
  split <;> norm_num

/-- The Verlinde formula of the `ℤ/3` factor. -/
theorem z3S_verlinde (x y z : Fin 3) : verlindeSum z3S 0 x y z = (z3Fusion x y z : ℂ) := by
  have h : verlindeSum z3S 0 x y z
      = (1 + om ^ (2 * (x : ℕ) + 2 * (y : ℕ) + 4 * (z : ℕ))
          + om ^ (2 * (2 * (x : ℕ) + 2 * (y : ℕ) + 4 * (z : ℕ)))) / 3 := by
    have h0 : ∀ l, z3S 0 l = 1 / ((√3 : ℝ) : ℂ) := fun l => by simp [z3S]
    have h1 : ∀ a b c : ℂ, a / ((√3 : ℝ) : ℂ) * (b / ((√3 : ℝ) : ℂ)) * (c / ((√3 : ℝ) : ℂ))
        / (1 / ((√3 : ℝ) : ℂ)) = a * b * c / 3 := fun a b c => by
      have := sqrt3_ne
      rw [← sqrt3_sq]; field_simp
    rw [verlindeSum, Fin.sum_univ_three]
    simp only [star_z3S, h0]
    simp only [z3S, Matrix.of_apply, h1, ← pow_add, ← add_div]
    congr 1
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  rw [h, om_char_sum, z3Fusion]
  have h2 : (2 * (x : ℕ) + 2 * (y : ℕ) + 4 * (z : ℕ)) % 3 = 0 ↔ x + y = z := by
    clear h; revert x y z; decide
  simp only [h2]
  split <;> norm_num

/-- `-√3 i = 1 + 2ω²`, the Gauss sum of the `ℤ/3` factor. -/
theorem sqrt3_mul_I : ((√3 : ℝ) : ℂ) * -Complex.I = 1 + 2 * om ^ 2 := by
  have h : om = -1 / 2 + ((√3 : ℝ) : ℂ) / 2 * Complex.I := by
    rw [om, show 2 * (π : ℂ) * Complex.I / 3 = ((π - π / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub,
      Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  linear_combination 2 * h - 2 * om_sum

/-- `(S T)³ = -i S²` for the `ℤ/3` factor; `-i = exp(2πi c/8)` with `c = 6`. -/
theorem z3S_modular_rel :
    (z3S * Matrix.diagonal z3Theta) ^ 3 = (-Complex.I) • z3S ^ 2 := by
  refine SelfDualModularData.rel_of_entries z3S z3Theta _ fun x y => ?_
  have h3 := sqrt3_ne
  have hI : -Complex.I = (1 + 2 * om ^ 2) / ((√3 : ℝ) : ℂ) := by
    rw [eq_div_iff h3, ← sqrt3_mul_I]; ring
  have h4 : om ^ 4 = om := by linear_combination om * om_pow_three
  have h8 : om ^ 8 = om ^ 2 := by linear_combination (om ^ 5 + om ^ 2) * om_pow_three
  rw [hI, Fin.sum_univ_three]
  fin_cases x <;> fin_cases y <;> simp [z3S, z3Theta, h4, h8] <;> field_simp <;>
    first
    | ring1
    | linear_combination (om ^ 3 + om ^ 2 + 1) * om_pow_three
    | linear_combination (om ^ 2 + om ^ 4) * (om ^ 3 + 1) * om_pow_three
    | linear_combination (om + 2 * om ^ 3 * (om ^ 3 + 1)) * om_pow_three

/-- The Fibonacci `S`-matrix as a complex matrix. -/
noncomputable def fibSC : Matrix (Fin 2) (Fin 2) ℂ := fibS.map (fun x : ℝ => (x : ℂ))

theorem star_fibSC (a b : Fin 2) : star (fibSC a b) = fibSC a b := Complex.conj_ofReal _

theorem fibSC_transpose : fibSCᵀ = fibSC := by
  have h : fibSᵀ = fibS := by rw [fibS_eq]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  ext a b
  exact congrArg Complex.ofReal (congrFun (congrFun h a) b)

theorem fibSC_conjTranspose : fibSCᴴ = fibSC := by
  ext a b
  rw [Matrix.conjTranspose_apply, star_fibSC]
  exact congrFun (congrFun fibSC_transpose a) b

theorem fibSC_sq : fibSC * fibSC = 1 := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M.map Complex.ofRealHom) fib_orth
  simp only [Matrix.map_mul, Matrix.map_one, map_zero, map_one] at h
  conv_lhs => enter [2]; rw [← fibSC_transpose]
  exact h

theorem fibSC_verlinde (a b c : Fin 2) : verlindeSum fibSC 0 a b c = (fibFusion a b c : ℂ) := by
  have h := congrArg Complex.ofReal (fib_verlinde a b c)
  push_cast at h
  unfold verlindeSum
  simp only [star_fibSC]
  exact h

/-- The twists `(1, exp(6πi/5))` of the Fibonacci factor with spin `3/5`. -/
noncomputable def fibThetaBar : Fin 2 → ℂ := fun a => star (fibTheta a)

/-- The complex conjugate of `fib_rel`. -/
theorem fibSC_modular_rel :
    (fibSC * Matrix.diagonal fibThetaBar) ^ 3
      = star (SelfDualModularData.fibV ^ 7) • fibSC ^ 2 := by
  refine SelfDualModularData.rel_of_entries fibSC fibThetaBar _ fun a b => ?_
  have h := congrArg star (fib_rel a b)
  have hs : ∀ a b, star ((fibS a b : ℝ) : ℂ) = ((fibS a b : ℝ) : ℂ) := star_fibSC
  simp only [star_mul', star_sum, hs] at h
  exact h

/-! ### The matrices of the library, as complex matrices -/

/-- `ζ = exp(2πi/15)`. -/
noncomputable def ze : ℂ := Complex.exp (2 * π * Complex.I / 15)

/-- Evaluation of a coefficient vector at `ζ = exp(2πi/15)`. -/
noncomputable def evalC (x : QCyc15) : ℂ := ∑ i, (x.coeffs i : ℂ) * ze ^ (i : ℕ)

/-- The `S`-matrix of `SU3k2SMatrix.lean`, without its factor 15, as a complex matrix. -/
noncomputable def suS : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun i j => evalC (S i j) / 15

/-- The diagonal of the `T`-matrix of `SU3k2SMatrix.lean`. -/
noncomputable def suTdiag : Fin 6 → ℂ :=
  ![evalC T0, evalC T1, evalC T1, evalC T3, evalC T3, evalC T5]

/-- The `T`-matrix of `SU3k2SMatrix.lean` as a complex matrix. -/
noncomputable def suT : Matrix (Fin 6) (Fin 6) ℂ := Matrix.diagonal suTdiag

/-- The relabelling: vacuum `(1,0)`, fundamental `(τ,1)`, antifundamental `(τ,2)`, sym `(1,2)`,
sym-bar `(1,1)`, adjoint `(τ,0)`. -/
def relabel : Fin 6 ≃ Fin 2 × Fin 3 where
  toFun := ![(0, 0), (1, 1), (1, 2), (0, 2), (0, 1), (1, 0)]
  invFun p := ![![0, 4, 3], ![5, 1, 2]] p.1 p.2
  left_inv := by decide
  right_inv := by decide

/-- The names of the six labels, in the order of the matrix. -/
def suObj : Fin 6 → SU3k2Obj := ![.vac, .fund, .conj, .sym, .symbar, .adj]

theorem suObj_bijective : Function.Bijective suObj := by decide

theorem ze_cyclo : ze ^ 8 - ze ^ 7 + ze ^ 5 - ze ^ 4 + ze ^ 3 - ze + 1 = 0 := by
  have hp : IsPrimitiveRoot ze 15 := by
    simpa [ze] using Complex.isPrimitiveRoot_exp 15 (by norm_num)
  have h15 := hp.pow_eq_one
  have h3 : ze ^ 3 - 1 ≠ 0 := sub_ne_zero.2 (hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
  have h5 : ze ^ 5 - 1 ≠ 0 := sub_ne_zero.2 (hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
  have h1 : ze ^ 2 + ze + 1 ≠ 0 := fun h => h3 (by linear_combination (ze - 1) * h)
  have h : (ze ^ 5 - 1) * (ze ^ 2 + ze + 1)
      * (ze ^ 8 - ze ^ 7 + ze ^ 5 - ze ^ 4 + ze ^ 3 - ze + 1) = 0 := by
    linear_combination h15
  exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero h5 h1)

theorem om_eq : om = ze ^ 5 := by
  rw [om, ze, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring

theorem ze_pow_fifteen : ze ^ 15 = 1 := by
  linear_combination (ze ^ 5 - 1) * (ze ^ 2 + ze + 1) * ze_cyclo

/-! Powers of `ζ` in the basis `1, ζ, …, ζ⁷`. -/

theorem ze8 : ze ^ 8 = -1 + ze - ze ^ 3 + ze ^ 4 - ze ^ 5 + ze ^ 7 := by
  linear_combination ze_cyclo
theorem ze9 : ze ^ 9 = -1 + ze ^ 2 - ze ^ 3 - ze ^ 6 + ze ^ 7 := by
  linear_combination ze * ze8 + ze8
theorem ze10 : ze ^ 10 = -1 - ze ^ 5 := by linear_combination ze * ze9 + ze8
theorem ze11 : ze ^ 11 = -ze - ze ^ 6 := by linear_combination ze * ze10
theorem ze12 : ze ^ 12 = -ze ^ 2 - ze ^ 7 := by linear_combination ze * ze11
theorem ze13 : ze ^ 13 = 1 - ze - ze ^ 4 + ze ^ 5 - ze ^ 7 := by
  linear_combination ze * ze12 - ze8
theorem ze14 : ze ^ 14 = 1 - ze ^ 2 + ze ^ 3 - ze ^ 4 + ze ^ 6 - ze ^ 7 := by
  linear_combination ze ^ 4 * ze10 - ze9

theorem two_cos_ze (t : ℝ) (k : ℕ) (hk : k ≤ 15) (ht : t = 2 * π * k / 15) :
    ((2 * Real.cos t : ℝ) : ℂ) = ze ^ k + ze ^ (15 - k) := by
  have h1 : ze ^ k = Complex.exp ((t : ℂ) * Complex.I) := by
    rw [ze, ← Complex.exp_natCast_mul, ht]; congr 1; push_cast; ring
  have h2 : ze ^ (15 - k) = Complex.exp (-(t : ℂ) * Complex.I) := by
    have h3 : ze ^ (15 - k) * ze ^ k = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hk, ze_pow_fifteen]
    rw [neg_mul, Complex.exp_neg, ← h1]
    exact eq_inv_of_mul_eq_one_left h3
  push_cast
  rw [Complex.cos, h1, h2]; ring

/-- The golden ratio in `ℚ(ζ₁₅)`. -/
theorem phi_eq_ze : ((Real.goldenRatio : ℝ) : ℂ) = 1 - ze ^ 2 + ze ^ 3 - ze ^ 7 := by
  have h : Real.goldenRatio = -(2 * Real.cos (2 * π * (6 : ℕ) / 15)) := by
    rw [SelfDualModularData.phi_eq_cos,
      show 2 * π * ((6 : ℕ) : ℝ) / 15 = π - π / 5 by push_cast; ring, Real.cos_pi_sub]
    ring
  rw [h, Complex.ofReal_neg, two_cos_ze _ 6 (by norm_num) rfl]
  linear_combination -ze9

/-- `√3 · √(2+φ) = 1/S₀₀` in `ℚ(ζ₁₅)`. -/
theorem sqrt3_mul_fibD : ((√3 : ℝ) : ℂ) * (fibD : ℂ)
    = 2 - 2 * ze + ze ^ 2 + ze ^ 3 - 2 * ze ^ 4 + 2 * ze ^ 5 - 3 * ze ^ 7 := by
  have h : √3 * fibD = 2 * Real.cos (2 * π * (2 : ℕ) / 15) - 2 * Real.cos (2 * π * (7 : ℕ) / 15) := by
    have h3 : √3 = 2 * Real.cos (π / 6) := by rw [Real.cos_pi_div_six]; ring
    rw [h3, fibD_eq_cos, show 2 * π * ((2 : ℕ) : ℝ) / 15 = π / 6 + π / 10 by push_cast; ring,
      show 2 * π * ((7 : ℕ) : ℝ) / 15 = π - (π / 6 - π / 10) by push_cast; ring, Real.cos_pi_sub,
      Real.cos_add, Real.cos_sub]
    ring
  rw [← Complex.ofReal_mul, h, Complex.ofReal_sub, two_cos_ze _ 2 (by norm_num) rfl,
    two_cos_ze _ 7 (by norm_num) rfl]
  linear_combination ze13 - ze8

theorem evalC_mk (a b c d e f g h : ℚ) :
    evalC ⟨![a, b, c, d, e, f, g, h]⟩ = a + b * ze + c * ze ^ 2 + d * ze ^ 3 + e * ze ^ 4
      + f * ze ^ 5 + g * ze ^ 6 + h * ze ^ 7 := by
  simp [evalC, Fin.sum_univ_eight]

/-- The nine entry classes times `√3 √(2+φ)`. -/
theorem evalC_classes :
    let W : ℂ := ((√3 : ℝ) : ℂ) * (fibD : ℂ)
    let p : ℂ := ((Real.goldenRatio : ℝ) : ℂ)
    evalC sA * W = 15 ∧ evalC sB * W = 15 * p ∧ evalC sC * W = -15 * om ^ 2 ∧
    evalC sD * W = -15 * om ∧ evalC sE * W = 15 * p * om ∧ evalC sF * W = 15 * p * om ^ 2 ∧
    evalC sG * W = 15 * om ∧ evalC sH * W = 15 * om ^ 2 ∧ evalC sI * W = -15 := by
  have ze17 : ze ^ 17 = ze ^ 2 := by linear_combination ze ^ 2 * ze_pow_fifteen
  simp only [sqrt3_mul_fibD, phi_eq_ze, om_eq, sA, sB, sC, sD, sE, sF, sG, sH, sI, evalC_mk]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring_nf <;>
    simp only [ze8, ze9, ze10, ze11, ze12, ze13, ze14, ze17] <;> ring

/-! ### The factorization -/

/-- **The `S`-matrix of SU(3)₂ is `S_Fib ⊗ S_{ℤ/3}` under the relabelling.** -/
theorem suS_eq : suS = (fibSC ⊗ₖ z3S).submatrix relabel relabel := by
  obtain ⟨hA, hB, hC, hD, hE, hF, hG, hH, hI⟩ := evalC_classes
  have h3 := sqrt3_ne
  have hD0 : (fibD : ℂ) ≠ 0 := by exact_mod_cast fibD_pos.ne'
  have key : ∀ e c w : ℂ, e * (((√3 : ℝ) : ℂ) * (fibD : ℂ)) = 15 * c * w →
      e / 15 = c / (fibD : ℂ) * (w / ((√3 : ℝ) : ℂ)) := fun e c w h => by
    field_simp; linear_combination h
  have f00 : fibSC 0 0 = 1 / (fibD : ℂ) := by simp [fibSC, fibS_eq]
  have f01 : fibSC 0 1 = ((Real.goldenRatio : ℝ) : ℂ) / (fibD : ℂ) := by simp [fibSC, fibS_eq]
  have f10 : fibSC 1 0 = ((Real.goldenRatio : ℝ) : ℂ) / (fibD : ℂ) := by simp [fibSC, fibS_eq]
  have f11 : fibSC 1 1 = -1 / (fibD : ℂ) := by simp [fibSC, fibS_eq]
  have h4 : om ^ 4 = om := by linear_combination om * om_pow_three
  have h8 : om ^ 8 = om ^ 2 := by linear_combination (om ^ 5 + om ^ 2) * om_pow_three
  have g : ∀ x y : Fin 3, z3S x y = om ^ (2 * (x : ℕ) * (y : ℕ)) / ((√3 : ℝ) : ℂ) :=
    fun _ _ => rfl
  generalize ((Real.goldenRatio : ℝ) : ℂ) = p at hB hE hF f01 f10
  ext i j
  rw [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, g]
  fin_cases i <;> fin_cases j <;>
    simp [suS, S, relabel, f00, f01, f10, f11, h4, h8, -one_div] <;>
    refine key _ _ _ ?_ <;>
    first
    | linear_combination hA
    | linear_combination hB
    | linear_combination hC
    | linear_combination hD
    | linear_combination hE
    | linear_combination hF
    | linear_combination hG
    | linear_combination hH
    | linear_combination hI

/-- The entries: `S((a,x),(b,y)) = S_Fib(a,b) ω^(2xy)/√3`. -/
theorem suS_apply (i j : Fin 6) :
    suS i j = (fibS (relabel i).1 (relabel j).1 : ℂ)
      * (Complex.exp (2 * π * Complex.I / 3) ^ (2 * ((relabel i).2 : ℕ) * ((relabel j).2 : ℕ))
        / ((√3 : ℝ) : ℂ)) := by
  rw [suS_eq]; rfl

theorem star_fibV : star SelfDualModularData.fibV = Complex.exp (-(π * Complex.I / 10)) := by
  rw [SelfDualModularData.fibV, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [neg_div, Complex.conj_ofNat]

theorem fibThetaBar_one : fibThetaBar 1 = ze ^ 9 := by
  change star (SelfDualModularData.fibV ^ 8) = _
  rw [star_pow, star_fibV, ze, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
    Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-1, by push_cast; ring⟩

/-- The `T`-matrix in terms of the factors: `T = exp(-2πi c/24) (θ ⊗ η)` with `c = 16/5`. -/
theorem suT_eq : suT = Complex.exp (-(2 * π * Complex.I * (16 / 5) / 24)) •
    (Matrix.diagonal fibThetaBar ⊗ₖ Matrix.diagonal z3Theta).submatrix relabel relabel := by
  have hc : Complex.exp (-(2 * π * Complex.I * (16 / 5) / 24)) = ze ^ 13 := by
    rw [ze, ← Complex.exp_natCast_mul, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; ring⟩
  have h0 : fibThetaBar 0 = 1 := by simp [fibThetaBar, fibTheta]
  have h5 := ze_pow_fifteen
  rw [hc, Matrix.diagonal_kronecker_diagonal, Matrix.submatrix_diagonal_equiv, suT,
    ← Matrix.diagonal_smul]
  congr 1
  funext i
  fin_cases i <;>
    simp [suTdiag, relabel, h0, fibThetaBar_one, z3Theta, om_eq, T0, T1, T3, T5, QCyc15.zeta2,
      QCyc15.zeta7, evalC_mk]
  · linear_combination -ze13
  · linear_combination (-ze ^ 17 - ze ^ 2) * h5
  · linear_combination (-ze ^ 17 - ze ^ 2) * h5
  · linear_combination -ze ^ 8 * h5 - ze8
  · linear_combination -ze ^ 8 * h5 - ze8
  · linear_combination -ze ^ 7 * h5

/-! ### Consequences for SU(3)₂ -/

theorem suS_transpose : suSᵀ = suS := by
  rw [suS_eq, Matrix.transpose_submatrix, ← Matrix.kroneckerMap_transpose, fibSC_transpose,
    z3S_transpose]

/-- **`S` is unitary.** -/
theorem suS_mul_conjTranspose : suS * suSᴴ = 1 := by
  have h := kronecker_mul_conjTranspose (A := fibSC) (B := z3S)
    (by rw [fibSC_conjTranspose, fibSC_sq]) z3S_mul_conjTranspose
  rw [suS_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h,
    Matrix.submatrix_one_equiv]

/-- **`S² = C`**, the permutation matrix of the charge conjugation `su3k2Conj`: it exchanges
fundamental with antifundamental and sym with sym-bar, and fixes vacuum and adjoint. -/
theorem suS_sq (i j : Fin 6) :
    (suS * suS) i j = if su3k2Conj (suObj i) = suObj j then 1 else 0 := by
  rw [suS_eq, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, fibSC_sq,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, z3S_sq, Matrix.one_apply, ite_zero_mul_ite_zero,
    one_mul]
  have h : ((relabel i).1 = (relabel j).1 ∧ (relabel i).2 + (relabel j).2 = 0)
      ↔ su3k2Conj (suObj i) = suObj j := by revert i j; decide
  simp only [h]

/-- **Verlinde formula, factorized.** With the complex conjugate on the third row, the Verlinde
sum of `S` is the product of the fusion coefficients of the two factors. -/
theorem suS_verlinde (i j k : Fin 6) :
    ∑ l, suS i l * suS j l * star (suS k l) / suS 0 l
      = ((fibFusion (relabel i).1 (relabel j).1 (relabel k).1
          * z3Fusion (relabel i).2 (relabel j).2 (relabel k).2 : ℕ) : ℂ) := by
  change verlindeSum suS 0 i j k = _
  rw [suS_eq, verlindeSum_submatrix, verlindeSum_kronecker, Nat.cast_mul]
  exact congrArg₂ _ (fibSC_verlinde _ _ _) (z3S_verlinde _ _ _)

/-- The declared fusion table of SU(3)₂ is the product of the Fibonacci and `ℤ/3` tables. -/
theorem su3k2Fusion_eq (i j k : Fin 6) :
    su3k2Fusion (suObj i) (suObj j) (suObj k)
      = fibFusion (relabel i).1 (relabel j).1 (relabel k).1
          * z3Fusion (relabel i).2 (relabel j).2 (relabel k).2 := by
  revert i j k; decide

/-- **The Verlinde formula gives the declared fusion table**, all 216 entries. -/
theorem suS_verlinde_table (i j k : Fin 6) :
    ∑ l, suS i l * suS j l * star (suS k l) / suS 0 l
      = (su3k2Fusion (suObj i) (suObj j) (suObj k) : ℂ) := by
  rw [suS_verlinde, su3k2Fusion_eq]

/-- **`(S T)³ = S²`** for the matrices of the library. The factor `exp(-2πi c/24)` in `T`
absorbs the phase `exp(2πi c/8)`, `c = 16/5`. -/
theorem suS_mul_suT_pow_three : (suS * suT) ^ 3 = suS ^ 2 := by
  have h := kronecker_modular_rel fibSC_modular_rel z3S_modular_rel
  set M := fibSC ⊗ₖ z3S
  set D := Matrix.diagonal fibThetaBar ⊗ₖ Matrix.diagonal z3Theta
  have hs : ∀ (N : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) (n : ℕ),
      (N.submatrix relabel relabel) ^ n = (N ^ n).submatrix relabel relabel := fun N n => by
    induction n with
    | zero => rw [pow_zero, pow_zero, Matrix.submatrix_one_equiv]
    | succ n ih => rw [pow_succ, pow_succ, ih, Matrix.submatrix_mul_equiv]
  have hphase : Complex.exp (-(2 * π * Complex.I * (16 / 5) / 24)) ^ 3
      * (star (SelfDualModularData.fibV ^ 7) * -Complex.I) = 1 := by
    have hI : -Complex.I = Complex.exp (-(π / 2 * Complex.I)) := by
      rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    rw [star_pow, star_fibV, hI, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
      ← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_one_iff]
    exact ⟨-1, by push_cast; ring⟩
  rw [suT_eq, suS_eq, Matrix.mul_smul, Matrix.submatrix_mul_equiv, smul_pow, hs, hs, h]
  ext i j
  simp only [Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul]
  rw [← mul_assoc, hphase, one_mul]

end SKEFTHawking.SU3k2
