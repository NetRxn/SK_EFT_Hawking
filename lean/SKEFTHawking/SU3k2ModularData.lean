import SKEFTHawking.SU3k2SMatrix
import SKEFTHawking.SU3kFusion
import SKEFTHawking.SelfDualModularData

/-!
# The modular data of SU(3)₂ is that of Fibonacci times `ℤ/3`

**General part.** `IsModularData S θ v C z` is the list of relations for an `S`-matrix, twists `θ`,
a vacuum `v`, a charge conjugation `C` that may be nontrivial, and a phase `z`: `S` is symmetric and
unitary, `S² = C`, `(S T)³ = z S²`, `C` fixes the vacuum and the vacuum row of `S` has no zero.
The fusion rules are not part of the definition. `C² = 1` follows
(`IsModularData.conj_conj`), and so do `|z| = 1` (`IsModularData.norm_phase`) and the two vacuum
rules of the Verlinde coefficients (`verlindeSum_vacuum_left`, `verlindeSum_vacuum_right`).

* `SelfDualModularData.isModularData`: self-dual modular data are the case `C = 1`.
* `IsModularData.kronecker`: a Kronecker product of two sets of modular data is again one. Its
  Verlinde coefficients are the products (`verlindeSum_kronecker`).

**SU(3)₂.** `SU3k2SMatrix.lean` stores `15 · S` and the entries of `T` for SU(3)₂ as coefficient
vectors over `ℚ(ζ₁₅)`. Here they are evaluated at `ζ = exp(2πi/15)`, which gives complex matrices
`suS` and `suT`; `suT` is assembled from the stored entries `T0`, `T1` (twice), `T3` (twice), `T5`.
The basis is, in this order, vacuum, fundamental, antifundamental, sym, sym-bar, adjoint. With the
relabelling

  vacuum `(1, 0)`, fundamental `(τ, 1)`, antifundamental `(τ, 2)`, sym `(1, 2)`, sym-bar `(1, 1)`,
  adjoint `(τ, 0)`

(`relabel`) and `ω = exp(2πi/3)`:

* `S((a,x),(b,y)) = S_Fib(a,b) · ω^(2xy) / √3` (`suS_eq`);
* `T((a,x)) = exp(-2πi c/24) θ(a) η(x)` with `c = 16/5`, `θ = (1, exp(6πi/5))`,
  `η = (1, ω², ω²)` (`suT_eq`). The Fibonacci factor has spin `3/5`: its twist is the complex
  conjugate of `fibTheta`, which has spin `2/5`.

So SU(3)₂ satisfies `IsModularData` (`suS_isModularData`), as a product of two factors:

* `S` is symmetric and `S Sᴴ = 1` (`suS_transpose`, `suS_mul_conjTranspose`);
* `S² = C`, the charge conjugation `su3k2Conj` (`suS_sq`). `C ≠ 1`: the objects are not all
  self-dual, so `SelfDualModularData` does not apply and the Verlinde formula needs the complex
  conjugate;
* the Verlinde sum of `S` is the product of the coefficients of the factors (`suS_verlinde`) and
  equals the declared table `su3k2Fusion`, all 216 entries (`suS_verlinde_table`). The entries
  `S_0l` in the denominators are not zero (`suS_vacuum_ne`);
* `(S T)³ = S²` (`suS_mul_suT_pow_three`). The phase `exp(2πi c/8)` is already absorbed in `T`.

**Scope.** These are identities of finite modular data. They are not an equivalence of modular
categories and say nothing about `F`- or `R`-symbols, braid matrices or gates. `IsModularData` is a
list of necessary conditions; it does not guarantee that a category exists. The multiplication of
`QCyc15` is not used, only the coefficients. `evalC` is not proved to be a ring homomorphism or
injective, so nothing is concluded about products in `QCyc15`. The choice `ζ = exp(2πi/15)`
matters: other primitive roots give Galois conjugates.

**Source.** The factorization is known: level-rank duality relates SU(3)₂ to SU(2)₃, and the `ℤ/3`
simple currents split off because `gcd(3, 2) = 1` (Di Francesco, Mathieu and Sénéchal, *Conformal
Field Theory*). No novelty is claimed.
-/

open Matrix
open scoped Kronecker Real

namespace SKEFTHawking

/-! ### Modular data with a charge conjugation -/

section General

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The Verlinde sum `∑_l S_il S_jl conj(S_kl) / S_vl`, with vacuum label `v`. -/
noncomputable def verlindeSum (S : Matrix m m ℂ) (v i j k : m) : ℂ :=
  ∑ l, S i l * S j l * star (S k l) / S v l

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

/-- The Verlinde sum after a relabelling. -/
theorem verlindeSum_submatrix (S : Matrix n n ℂ) (e : m ≃ n) (v i j k : m) :
    verlindeSum (S.submatrix e e) v i j k = verlindeSum S (e v) (e i) (e j) (e k) :=
  e.sum_comp fun l => S (e i) l * S (e j) l * star (S (e k) l) / S (e v) l

variable [DecidableEq m] [DecidableEq n]

/-- If two factors satisfy `(S T)³ = z S²`, so does the product, with the product of the phases. -/
theorem kronecker_modular_rel {A D : Matrix m m ℂ} {B E : Matrix n n ℂ} {a b : ℂ}
    (hA : (A * D) ^ 3 = a • A ^ 2) (hB : (B * E) ^ 3 = b • B ^ 2) :
    ((A ⊗ₖ B) * (D ⊗ₖ E)) ^ 3 = (a * b) • (A ⊗ₖ B) ^ 2 := by
  simp only [pow_succ, pow_zero, one_mul] at hA hB ⊢
  simp only [← Matrix.mul_kronecker_mul, hA, hB, Matrix.smul_kronecker, Matrix.kronecker_smul,
    smul_smul, mul_comm b a]

/-- **Modular data with a charge conjugation.** `S` is the `S`-matrix, `θ` the diagonal of `T`, `v`
the vacuum, `C` the charge conjugation and `z` a phase. `θ` may contain a common factor: `θ v = 1`
is not required, and changing the factor changes `z` (`IsModularData.smul_twist`). The fusion rules
are not part of the definition. These are necessary conditions, not a realizability statement:
integrality and nonnegativity of the Verlinde sums and the sign of `S` are not imposed. For example
`-S` with phase `-z` also satisfies the relations. -/
structure IsModularData (S : Matrix m m ℂ) (θ : m → ℂ) (v : m) (C : Equiv.Perm m) (z : ℂ) :
    Prop where
  /-- `Sᵀ = S`. -/
  symm : Sᵀ = S
  /-- `S Sᴴ = 1`. -/
  unitary : S * Sᴴ = 1
  /-- `S²` is the permutation matrix of `C`. -/
  sq : ∀ i j, (S * S) i j = if C i = j then 1 else 0
  /-- The vacuum is its own conjugate. -/
  conj_vacuum : C v = v
  /-- No vacuum-row entry vanishes, so the Verlinde quotient is a true quotient. -/
  vacuum_ne : ∀ l, S v l ≠ 0
  /-- The entries of `T` have absolute value one. -/
  twist_norm : ∀ i, ‖θ i‖ = 1
  /-- `(S T)³ = z S²`. -/
  modular_rel : (S * Matrix.diagonal θ) ^ 3 = z • S ^ 2

namespace IsModularData

variable {S : Matrix m m ℂ} {θ : m → ℂ} {v : m} {C : Equiv.Perm m} {z : ℂ}

/-- The symmetry of `S`, entry by entry. -/
theorem apply_comm (h : IsModularData S θ v C z) (i j : m) : S i j = S j i :=
  congrFun (congrFun h.symm j) i

/-- **`C² = 1`.** It follows from the symmetry of `S`. -/
theorem conj_conj (h : IsModularData S θ v C z) (i : m) : C (C i) = i := by
  have hs : (S * S)ᵀ = S * S := by rw [Matrix.transpose_mul, h.symm]
  have h1 := congrFun (congrFun hs (C i)) i
  rw [Matrix.transpose_apply, h.sq, h.sq, ite_eq_left rfl] at h1
  by_contra hne
  rw [ite_eq_right hne] at h1
  exact one_ne_zero h1

/-- The complex conjugate of `S` is `S` with a conjugated label. -/
theorem star_apply (h : IsModularData S θ v C z) (i j : m) : star (S i j) = S (C i) j := by
  have h1 : S * S * Sᴴ = S := by rw [Matrix.mul_assoc, h.unitary, Matrix.mul_one]
  have h2 := congrFun (congrFun h1 (C i)) j
  rw [Matrix.mul_apply] at h2
  simp only [h.sq, h.conj_conj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Matrix.conjTranspose_apply] at h2
  rw [h.apply_comm i j, h2]

/-- Fusion with the vacuum: `N_0j^k = δ_jk`. -/
theorem verlindeSum_vacuum_left (h : IsModularData S θ v C z) (j k : m) :
    verlindeSum S v v j k = if j = k then 1 else 0 := by
  calc verlindeSum S v v j k = (S * Sᴴ) j k := by
        rw [verlindeSum, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Matrix.conjTranspose_apply, mul_assoc, mul_div_cancel_left₀ _ (h.vacuum_ne l)]
    _ = _ := by rw [h.unitary, Matrix.one_apply]

/-- **The vacuum occurs in `i × j` exactly for `j = C i`**: `N_ij^0 = C_ij`. -/
theorem verlindeSum_vacuum_right (h : IsModularData S θ v C z) (i j : m) :
    verlindeSum S v i j v = if C i = j then 1 else 0 := by
  calc verlindeSum S v i j v = (S * S) i j := by
        rw [verlindeSum, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [h.star_apply, h.conj_vacuum, mul_div_cancel_right₀ _ (h.vacuum_ne l),
          h.apply_comm j l]
    _ = _ := h.sq i j

/-- The number `z` in `(S T)³ = z S²` is a phase. -/
theorem norm_phase (h : IsModularData S θ v C z) : ‖z‖ = 1 := by
  have hS : S ∈ Matrix.unitaryGroup m ℂ := Matrix.mem_unitaryGroup_iff.2 h.unitary
  have hT : Matrix.diagonal θ ∈ Matrix.unitaryGroup m ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h.twist_norm]
    norm_num
  have h1 := Matrix.mem_unitaryGroup_iff.1 (pow_mem (mul_mem hS hT) 3)
  have h2 := Matrix.mem_unitaryGroup_iff.1 (pow_mem hS 2)
  rw [h.modular_rel, star_smul, Matrix.smul_mul, Matrix.mul_smul, h2, smul_smul] at h1
  have h3 := congrFun (congrFun h1 v) v
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq] at h3
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 (by exact_mod_cast h3)

/-- **Products.** The Kronecker product of two sets of modular data is again one. The phases
multiply. The Verlinde coefficients multiply by `verlindeSum_kronecker`. -/
theorem kronecker {R : Matrix n n ℂ} {η : n → ℂ} {w : n} {D : Equiv.Perm n} {y : ℂ}
    (h : IsModularData S θ v C z) (k : IsModularData R η w D y) :
    IsModularData (S ⊗ₖ R) (fun p => θ p.1 * η p.2) (v, w) (Equiv.prodCongr C D) (z * y) where
  symm := by rw [← Matrix.kroneckerMap_transpose, h.symm, k.symm]
  unitary := Matrix.mem_unitaryGroup_iff.1 (Matrix.kronecker_mem_unitary
    (Matrix.mem_unitaryGroup_iff.2 h.unitary) (Matrix.mem_unitaryGroup_iff.2 k.unitary))
  sq i j := by
    rw [← Matrix.mul_kronecker_mul, Matrix.kroneckerMap_apply, h.sq, k.sq, ite_zero_mul_ite_zero,
      one_mul]
    simp [Prod.ext_iff]
  conj_vacuum := Prod.ext h.conj_vacuum k.conj_vacuum
  vacuum_ne l := mul_ne_zero (h.vacuum_ne l.1) (k.vacuum_ne l.2)
  twist_norm i := by rw [norm_mul, h.twist_norm, k.twist_norm, one_mul]
  modular_rel := by
    rw [← Matrix.diagonal_kronecker_diagonal]
    exact kronecker_modular_rel h.modular_rel k.modular_rel

private theorem submatrix_pow (N : Matrix n n ℂ) (e : m ≃ n) (k : ℕ) :
    (N.submatrix e e) ^ k = (N ^ k).submatrix e e := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.submatrix_one_equiv]
  | succ k ih => rw [pow_succ, pow_succ, ih, Matrix.submatrix_mul_equiv]

/-- Modular data after a relabelling `e`. -/
theorem submatrix {e : n ≃ m} (h : IsModularData S θ v C z) :
    IsModularData (S.submatrix e e) (θ ∘ e) (e.symm v) ((e.trans C).trans e.symm) z where
  symm := by rw [Matrix.transpose_submatrix, h.symm]
  unitary := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h.unitary,
      Matrix.submatrix_one_equiv]
  sq i j := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_apply, h.sq]
    simp [Equiv.symm_apply_eq]
  conj_vacuum := by simp [h.conj_vacuum]
  vacuum_ne l := by
    rw [Matrix.submatrix_apply, e.apply_symm_apply]
    exact h.vacuum_ne _
  twist_norm i := h.twist_norm _
  modular_rel := by
    rw [← Matrix.submatrix_diagonal_equiv, Matrix.submatrix_mul_equiv, submatrix_pow,
      h.modular_rel, submatrix_pow]
    rfl

/-- A common factor `u` of the twists changes the phase by `u³`. -/
theorem smul_twist {u : ℂ} (hu : ‖u‖ = 1) (h : IsModularData S θ v C z) :
    IsModularData S (fun i => u * θ i) v C (u ^ 3 * z) where
  symm := h.symm
  unitary := h.unitary
  sq := h.sq
  conj_vacuum := h.conj_vacuum
  vacuum_ne := h.vacuum_ne
  twist_norm i := by rw [norm_mul, hu, h.twist_norm, one_mul]
  modular_rel := by
    have hd : Matrix.diagonal (fun i => u * θ i) = u • Matrix.diagonal θ :=
      Matrix.diagonal_smul u θ
    rw [hd, Matrix.mul_smul, smul_pow, h.modular_rel, smul_smul]

end IsModularData

/-- **Self-dual modular data are the case `C = 1`**, with phase `exp(2πi c/8)`. -/
theorem SelfDualModularData.isModularData (D : SelfDualModularData) :
    IsModularData D.S D.θ D.vac 1 (Complex.exp (2 * π * Complex.I * (D.c : ℂ) / 8)) where
  symm := D.S_symm
  unitary := D.S_unitary
  sq i j := by rw [D.S_sq, Matrix.one_apply, Equiv.Perm.one_apply]
  conj_vacuum := rfl
  vacuum_ne := D.S_vacuum_ne
  twist_norm := D.θ_unit
  modular_rel := D.modular_rel

end General

end SKEFTHawking

open SKEFTHawking.FibonacciMTC

namespace SKEFTHawking.SU3k2

/-! ### The two factors -/

/-- `ω = exp(2πi/3)`. -/
noncomputable def zetaThree : ℂ := Complex.exp (2 * π * Complex.I / 3)

local notation "ω" => zetaThree

/-- `ω` is a primitive cube root of unity. -/
theorem zetaThree_isPrimitiveRoot : IsPrimitiveRoot ω 3 := by
  simpa [zetaThree] using Complex.isPrimitiveRoot_exp 3 (by norm_num)

/-- `ω³ = 1`. -/
theorem zetaThree_pow_three : ω ^ 3 = 1 := zetaThree_isPrimitiveRoot.pow_eq_one

/-- The cube roots of unity add up to zero. -/
theorem zetaThree_sum : ω ^ 2 + ω + 1 = 0 := by
  have h := zetaThree_isPrimitiveRoot.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  linear_combination h

/-- The complex conjugate of `ω` is `ω²`. -/
theorem star_zetaThree : star ω = ω ^ 2 := by
  have h : star ω * ω = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      zetaThree_isPrimitiveRoot.norm'_eq_one (by norm_num)]
    norm_num
  linear_combination ω ^ 2 * h - star ω * zetaThree_pow_three

private theorem sqrt3_sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private theorem sqrt3_ne : ((√3 : ℝ) : ℂ) ≠ 0 := by
  intro h; have := sqrt3_sq; rw [h] at this; norm_num at this

/-- The `S`-matrix of the `ℤ/3` factor, `ω^(2xy)/√3`. -/
noncomputable def z3S : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun x y => ω ^ (2 * (x : ℕ) * (y : ℕ)) / ((√3 : ℝ) : ℂ)

/-- The twists of the `ℤ/3` factor: spins `0, 2/3, 2/3`. -/
noncomputable def z3Theta : Fin 3 → ℂ := ![1, ω ^ 2, ω ^ 2]

/-- The fusion rules of the `ℤ/3` factor. -/
def z3Fusion (x y z : Fin 3) : ℕ := if x + y = z then 1 else 0

/-- The `S`-matrix of the `ℤ/3` factor is symmetric. -/
theorem z3S_transpose : z3Sᵀ = z3S := by
  ext x y
  simp only [z3S, Matrix.transpose_apply, Matrix.of_apply]
  congr 2; ring

/-- The character sum over `ℤ/3`. -/
theorem zetaThree_char_sum (k : ℕ) :
    1 + ω ^ k + ω ^ (2 * k) = if k % 3 = 0 then 3 else 0 := by
  have h1 : ω ^ k = ω ^ (k % 3) := pow_eq_pow_mod k zetaThree_pow_three
  have h2 : ω ^ (2 * k) = ω ^ (k % 3) * ω ^ (k % 3) := by rw [mul_comm, pow_mul, pow_two, h1]
  rw [h1, h2]
  have h3 : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have h4 := zetaThree_sum
  interval_cases k % 3
  · norm_num
  · simp; linear_combination h4
  · simp; linear_combination h4 + ω * zetaThree_pow_three

/-- The complex conjugate of an entry: the exponent is doubled. -/
theorem star_z3S (x y : Fin 3) :
    star (z3S x y) = ω ^ (4 * (x : ℕ) * (y : ℕ)) / ((√3 : ℝ) : ℂ) := by
  have h : star ((√3 : ℝ) : ℂ) = ((√3 : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [z3S, Matrix.of_apply, star_div₀, star_pow, star_zetaThree, h, ← pow_mul]
  congr 2; ring

/-- The `S`-matrix of the `ℤ/3` factor is unitary. -/
theorem z3S_mul_conjTranspose : z3S * z3Sᴴ = 1 := by
  ext x y
  have h : (z3S * z3Sᴴ) x y
      = (1 + ω ^ (2 * (x : ℕ) + 4 * (y : ℕ)) + ω ^ (2 * (2 * (x : ℕ) + 4 * (y : ℕ)))) / 3 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.conjTranspose_apply, star_z3S]
    simp only [z3S, Matrix.of_apply, div_mul_div_comm, ← pow_add, ← pow_two, sqrt3_sq, ← add_div]
    congr 1
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  rw [h, zetaThree_char_sum, Matrix.one_apply]
  have h2 : (2 * (x : ℕ) + 4 * (y : ℕ)) % 3 = 0 ↔ x = y := by clear h; revert x y; decide
  simp only [h2]
  split <;> norm_num

/-- `S²` of the `ℤ/3` factor is the permutation matrix of `x ↦ -x`. -/
theorem z3S_sq (x y : Fin 3) : (z3S * z3S) x y = if x + y = 0 then 1 else 0 := by
  have h : (z3S * z3S) x y
      = (1 + ω ^ (2 * (x : ℕ) + 2 * (y : ℕ)) + ω ^ (2 * (2 * (x : ℕ) + 2 * (y : ℕ)))) / 3 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [z3S, Matrix.of_apply, div_mul_div_comm, ← pow_add, ← pow_two, sqrt3_sq, ← add_div]
    congr 1
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  rw [h, zetaThree_char_sum]
  have h2 : (2 * (x : ℕ) + 2 * (y : ℕ)) % 3 = 0 ↔ x + y = 0 := by clear h; revert x y; decide
  simp only [h2]
  split <;> norm_num

/-- The Verlinde formula of the `ℤ/3` factor. -/
theorem z3S_verlinde (x y z : Fin 3) : verlindeSum z3S 0 x y z = (z3Fusion x y z : ℂ) := by
  have h : verlindeSum z3S 0 x y z
      = (1 + ω ^ (2 * (x : ℕ) + 2 * (y : ℕ) + 4 * (z : ℕ))
          + ω ^ (2 * (2 * (x : ℕ) + 2 * (y : ℕ) + 4 * (z : ℕ)))) / 3 := by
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
  rw [h, zetaThree_char_sum, z3Fusion]
  have h2 : (2 * (x : ℕ) + 2 * (y : ℕ) + 4 * (z : ℕ)) % 3 = 0 ↔ x + y = z := by
    clear h; revert x y z; decide
  simp only [h2]
  split <;> norm_num

/-- `-√3 i = 1 + 2ω²`, the Gauss sum of the `ℤ/3` factor. -/
theorem sqrt3_mul_I : ((√3 : ℝ) : ℂ) * -Complex.I = 1 + 2 * ω ^ 2 := by
  have h : ω = -1 / 2 + ((√3 : ℝ) : ℂ) / 2 * Complex.I := by
    rw [zetaThree,
      show 2 * (π : ℂ) * Complex.I / 3 = ((π - π / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub,
      Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  linear_combination 2 * h - 2 * zetaThree_sum

/-- `(S T)³ = -i S²` for the `ℤ/3` factor; `-i = exp(2πi c/8)` with `c = 6`. -/
theorem z3S_modular_rel :
    (z3S * Matrix.diagonal z3Theta) ^ 3 = (-Complex.I) • z3S ^ 2 := by
  refine SelfDualModularData.rel_of_entries z3S z3Theta _ fun x y => ?_
  have h3 := sqrt3_ne
  have hI : -Complex.I = (1 + 2 * ω ^ 2) / ((√3 : ℝ) : ℂ) := by
    rw [eq_div_iff h3, ← sqrt3_mul_I]; ring
  have hω := zetaThree_pow_three
  have h4 : ω ^ 4 = ω := by linear_combination ω * hω
  have h8 : ω ^ 8 = ω ^ 2 := by linear_combination (ω ^ 5 + ω ^ 2) * hω
  rw [hI, Fin.sum_univ_three]
  fin_cases x <;> fin_cases y <;> simp [z3S, z3Theta, h4, h8] <;> field_simp <;>
    first
    | ring1
    | linear_combination (ω ^ 3 + ω ^ 2 + 1) * hω
    | linear_combination (ω ^ 2 + ω ^ 4) * (ω ^ 3 + 1) * hω
    | linear_combination (ω + 2 * ω ^ 3 * (ω ^ 3 + 1)) * hω

/-- The `ℤ/3` factor is modular data with conjugation `x ↦ -x` and phase `-i`. -/
theorem z3S_isModularData :
    IsModularData z3S z3Theta 0 (Equiv.neg (Fin 3)) (-Complex.I) where
  symm := z3S_transpose
  unitary := z3S_mul_conjTranspose
  sq x y := by
    have h : x + y = 0 ↔ -x = y := by revert x y; decide
    simp only [z3S_sq, h, Equiv.neg_apply]
  conj_vacuum := by decide
  vacuum_ne l := by simp [z3S]
  twist_norm i := by
    have h := zetaThree_isPrimitiveRoot.norm'_eq_one (by norm_num)
    fin_cases i <;> simp [z3Theta, h]
  modular_rel := z3S_modular_rel

/-- The Fibonacci `S`-matrix as a complex matrix. -/
noncomputable def fibSC : Matrix (Fin 2) (Fin 2) ℂ := fibS.map (fun x : ℝ => (x : ℂ))

/-- The Fibonacci `S`-matrix is real. -/
theorem star_fibSC (a b : Fin 2) : star (fibSC a b) = fibSC a b := Complex.conj_ofReal _

/-- The Verlinde formula of the Fibonacci factor. -/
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

/-- The Fibonacci factor with spin `3/5`: modular data with trivial conjugation. The `S`-matrix is
that of `fibModular`, the twists and the phase are the complex conjugates. -/
theorem fibSC_isModularData :
    IsModularData fibSC fibThetaBar 0 1 (star (SelfDualModularData.fibV ^ 7)) where
  symm := fibModular.isModularData.symm
  unitary := fibModular.isModularData.unitary
  sq := fibModular.isModularData.sq
  conj_vacuum := rfl
  vacuum_ne := fibModular.isModularData.vacuum_ne
  twist_norm i := (norm_star _).trans (fibModular.θ_unit i)
  modular_rel := fibSC_modular_rel

/-! ### The matrices of the library, as complex matrices -/

/-- `ζ = exp(2πi/15)`. -/
noncomputable def zetaFifteen : ℂ := Complex.exp (2 * π * Complex.I / 15)

local notation "ζ" => zetaFifteen

/-- Evaluation of a coefficient vector at `ζ = exp(2πi/15)`. Not proved to be a ring homomorphism
or injective. -/
noncomputable def evalC (x : QCyc15) : ℂ := ∑ i, (x.coeffs i : ℂ) * ζ ^ (i : ℕ)

/-- The `S`-matrix of `SU3k2SMatrix.lean`, without its factor 15, as a complex matrix. -/
noncomputable def suS : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun i j => evalC (S i j) / 15

/-- The diagonal of the `T`-matrix, assembled from the stored entries `T0`, `T1` (twice), `T3`
(twice), `T5` of `SU3k2SMatrix.lean`. -/
noncomputable def suTdiag : Fin 6 → ℂ :=
  ![evalC T0, evalC T1, evalC T1, evalC T3, evalC T3, evalC T5]

/-- The `T`-matrix as a complex matrix, with diagonal `suTdiag`. -/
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

/-- Every object has exactly one label. -/
theorem suObj_bijective : Function.Bijective suObj := by decide

/-- The charge conjugation on the labels of the matrix: it exchanges fundamental with
antifundamental and sym with sym-bar. -/
def suConj : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 3 4

/-- `suConj` is the charge conjugation `su3k2Conj` of the library. -/
theorem suObj_suConj (i : Fin 6) : suObj (suConj i) = su3k2Conj (suObj i) := by
  revert i; decide

private theorem zeta_cyclo : ζ ^ 8 - ζ ^ 7 + ζ ^ 5 - ζ ^ 4 + ζ ^ 3 - ζ + 1 = 0 := by
  have hp : IsPrimitiveRoot ζ 15 := by
    simpa [zetaFifteen] using Complex.isPrimitiveRoot_exp 15 (by norm_num)
  have h15 := hp.pow_eq_one
  have h3 : ζ ^ 3 - 1 ≠ 0 := sub_ne_zero.2 (hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
  have h5 : ζ ^ 5 - 1 ≠ 0 := sub_ne_zero.2 (hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
  have h1 : ζ ^ 2 + ζ + 1 ≠ 0 := fun h => h3 (by linear_combination (ζ - 1) * h)
  have h : (ζ ^ 5 - 1) * (ζ ^ 2 + ζ + 1)
      * (ζ ^ 8 - ζ ^ 7 + ζ ^ 5 - ζ ^ 4 + ζ ^ 3 - ζ + 1) = 0 := by
    linear_combination h15
  exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero h5 h1)

/-- `ω = ζ⁵`. -/
theorem zetaThree_eq :ω = ζ ^ 5 := by
  rw [zetaThree, zetaFifteen, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring

private theorem zeta_pow15 : ζ ^ 15 = 1 := by
  linear_combination (ζ ^ 5 - 1) * (ζ ^ 2 + ζ + 1) * zeta_cyclo

/-! Powers of `ζ` in the basis `1, ζ, …, ζ⁷`. -/

private theorem zeta_pow8 : ζ ^ 8 = -1 + ζ - ζ ^ 3 + ζ ^ 4 - ζ ^ 5 + ζ ^ 7 := by
  linear_combination zeta_cyclo
private theorem zeta_pow9 : ζ ^ 9 = -1 + ζ ^ 2 - ζ ^ 3 - ζ ^ 6 + ζ ^ 7 := by
  linear_combination ζ * zeta_pow8 + zeta_pow8
private theorem zeta_pow10 : ζ ^ 10 = -1 - ζ ^ 5 := by
  linear_combination ζ * zeta_pow9 + zeta_pow8
private theorem zeta_pow11 : ζ ^ 11 = -ζ - ζ ^ 6 := by linear_combination ζ * zeta_pow10
private theorem zeta_pow12 : ζ ^ 12 = -ζ ^ 2 - ζ ^ 7 := by linear_combination ζ * zeta_pow11
private theorem zeta_pow13 : ζ ^ 13 = 1 - ζ - ζ ^ 4 + ζ ^ 5 - ζ ^ 7 := by
  linear_combination ζ * zeta_pow12 - zeta_pow8
private theorem zeta_pow14 : ζ ^ 14 = 1 - ζ ^ 2 + ζ ^ 3 - ζ ^ 4 + ζ ^ 6 - ζ ^ 7 := by
  linear_combination ζ ^ 4 * zeta_pow10 - zeta_pow9

private theorem two_cos_zeta (t : ℝ) (k : ℕ) (hk : k ≤ 15) (ht : t = 2 * π * k / 15) :
    ((2 * Real.cos t : ℝ) : ℂ) = ζ ^ k + ζ ^ (15 - k) := by
  have h1 : ζ ^ k = Complex.exp ((t : ℂ) * Complex.I) := by
    rw [zetaFifteen, ← Complex.exp_natCast_mul, ht]; congr 1; push_cast; ring
  have h2 : ζ ^ (15 - k) = Complex.exp (-(t : ℂ) * Complex.I) := by
    have h3 : ζ ^ (15 - k) * ζ ^ k = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hk, zeta_pow15]
    rw [neg_mul, Complex.exp_neg, ← h1]
    exact eq_inv_of_mul_eq_one_left h3
  push_cast
  rw [Complex.cos, h1, h2]; ring

/-- The golden ratio in `ℚ(ζ₁₅)`. -/
theorem goldenRatio_eq_zetaFifteen :
    ((Real.goldenRatio : ℝ) : ℂ) = 1 - ζ ^ 2 + ζ ^ 3 - ζ ^ 7 := by
  have h : Real.goldenRatio = -(2 * Real.cos (2 * π * (6 : ℕ) / 15)) := by
    rw [SelfDualModularData.phi_eq_cos,
      show 2 * π * ((6 : ℕ) : ℝ) / 15 = π - π / 5 by push_cast; ring, Real.cos_pi_sub]
    ring
  rw [h, Complex.ofReal_neg, two_cos_zeta _ 6 (by norm_num) rfl]
  linear_combination -zeta_pow9

/-- `√3 · √(2+φ) = 1/S₀₀` in `ℚ(ζ₁₅)`. -/
theorem sqrt3_mul_fibD : ((√3 : ℝ) : ℂ) * (fibD : ℂ)
    = 2 - 2 * ζ + ζ ^ 2 + ζ ^ 3 - 2 * ζ ^ 4 + 2 * ζ ^ 5 - 3 * ζ ^ 7 := by
  have h : √3 * fibD
      = 2 * Real.cos (2 * π * (2 : ℕ) / 15) - 2 * Real.cos (2 * π * (7 : ℕ) / 15) := by
    have h3 : √3 = 2 * Real.cos (π / 6) := by rw [Real.cos_pi_div_six]; ring
    rw [h3, fibD_eq_cos, show 2 * π * ((2 : ℕ) : ℝ) / 15 = π / 6 + π / 10 by push_cast; ring,
      show 2 * π * ((7 : ℕ) : ℝ) / 15 = π - (π / 6 - π / 10) by push_cast; ring, Real.cos_pi_sub,
      Real.cos_add, Real.cos_sub]
    ring
  rw [← Complex.ofReal_mul, h, Complex.ofReal_sub, two_cos_zeta _ 2 (by norm_num) rfl,
    two_cos_zeta _ 7 (by norm_num) rfl]
  linear_combination zeta_pow13 - zeta_pow8

private theorem evalC_mk (a b c d e f g h : ℚ) :
    evalC ⟨![a, b, c, d, e, f, g, h]⟩ = a + b * ζ + c * ζ ^ 2 + d * ζ ^ 3 + e * ζ ^ 4
      + f * ζ ^ 5 + g * ζ ^ 6 + h * ζ ^ 7 := by
  simp [evalC, Fin.sum_univ_eight]

/-- The nine entry classes times `√3 √(2+φ)`. -/
theorem evalC_classes :
    let W : ℂ := ((√3 : ℝ) : ℂ) * (fibD : ℂ)
    let p : ℂ := ((Real.goldenRatio : ℝ) : ℂ)
    evalC sA * W = 15 ∧ evalC sB * W = 15 * p ∧ evalC sC * W = -15 * ω ^ 2 ∧
    evalC sD * W = -15 * ω ∧ evalC sE * W = 15 * p * ω ∧ evalC sF * W = 15 * p * ω ^ 2 ∧
    evalC sG * W = 15 * ω ∧ evalC sH * W = 15 * ω ^ 2 ∧ evalC sI * W = -15 := by
  have zeta_pow17 : ζ ^ 17 = ζ ^ 2 := by linear_combination ζ ^ 2 * zeta_pow15
  simp only [sqrt3_mul_fibD, goldenRatio_eq_zetaFifteen, zetaThree_eq, sA, sB, sC, sD, sE, sF, sG,
    sH, sI, evalC_mk]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring_nf <;>
    simp only [zeta_pow8, zeta_pow9, zeta_pow10, zeta_pow11, zeta_pow12, zeta_pow13, zeta_pow14,
      zeta_pow17] <;> ring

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
  have h4 : ω ^ 4 = ω := by linear_combination ω * zetaThree_pow_three
  have h8 : ω ^ 8 = ω ^ 2 := by linear_combination (ω ^ 5 + ω ^ 2) * zetaThree_pow_three
  have g : ∀ x y : Fin 3, z3S x y = ω ^ (2 * (x : ℕ) * (y : ℕ)) / ((√3 : ℝ) : ℂ) :=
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

private theorem star_fibV :
    star SelfDualModularData.fibV = Complex.exp (-(π * Complex.I / 10)) := by
  rw [SelfDualModularData.fibV, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [neg_div, Complex.conj_ofNat]

/-- The nontrivial twist of the Fibonacci factor is `ζ⁹ = exp(6πi/5)`. -/
theorem fibThetaBar_one : fibThetaBar 1 = ζ ^ 9 := by
  change star (SelfDualModularData.fibV ^ 8) = _
  rw [star_pow, star_fibV, zetaFifteen, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
    Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-1, by push_cast; ring⟩

/-- The twists in terms of the factors: `exp(-2πi c/24) θ(a) η(x)` with `c = 16/5`. -/
theorem suTdiag_eq : suTdiag = fun i => Complex.exp (-(2 * π * Complex.I * (16 / 5) / 24)) *
    (fibThetaBar (relabel i).1 * z3Theta (relabel i).2) := by
  have hc : Complex.exp (-(2 * π * Complex.I * (16 / 5) / 24)) = ζ ^ 13 := by
    rw [zetaFifteen, ← Complex.exp_natCast_mul, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; ring⟩
  have h0 : fibThetaBar 0 = 1 := by simp [fibThetaBar, fibTheta]
  have h5 := zeta_pow15
  rw [hc]
  funext i
  fin_cases i <;>
    simp [suTdiag, relabel, h0, fibThetaBar_one, z3Theta, zetaThree_eq, T0, T1, T3, T5,
      QCyc15.zeta2, QCyc15.zeta7, evalC_mk]
  · linear_combination -zeta_pow13
  · linear_combination (-ζ ^ 17 - ζ ^ 2) * h5
  · linear_combination (-ζ ^ 17 - ζ ^ 2) * h5
  · linear_combination -ζ ^ 8 * h5 - zeta_pow8
  · linear_combination -ζ ^ 8 * h5 - zeta_pow8
  · linear_combination -ζ ^ 7 * h5

/-- The `T`-matrix in terms of the factors: `T = exp(-2πi c/24) (θ ⊗ η)` with `c = 16/5`. -/
theorem suT_eq : suT = Complex.exp (-(2 * π * Complex.I * (16 / 5) / 24)) •
    (Matrix.diagonal fibThetaBar ⊗ₖ Matrix.diagonal z3Theta).submatrix relabel relabel := by
  rw [Matrix.diagonal_kronecker_diagonal, Matrix.submatrix_diagonal_equiv, suT,
    ← Matrix.diagonal_smul, suTdiag_eq]
  rfl

/-! ### Consequences for SU(3)₂ -/

/-- **SU(3)₂ is modular data** with the charge conjugation `suConj`. It is the product of the
Fibonacci and `ℤ/3` factors after the relabelling, with the twists multiplied by
`exp(-2πi c/24)`, `c = 16/5`. This factor absorbs the phase `exp(2πi c/8)`, so the phase is `1`. -/
theorem suS_isModularData : IsModularData suS suTdiag 0 suConj 1 := by
  have hu : ‖Complex.exp (-(2 * π * Complex.I * (16 / 5) / 24))‖ = 1 := by
    rw [show -(2 * (π : ℂ) * Complex.I * (16 / 5) / 24)
      = ((-(2 * π * (16 / 5) / 24) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hphase : Complex.exp (-(2 * π * Complex.I * (16 / 5) / 24)) ^ 3
      * (star (SelfDualModularData.fibV ^ 7) * -Complex.I) = 1 := by
    have hI : -Complex.I = Complex.exp (-(π / 2 * Complex.I)) := by
      rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    rw [star_pow, star_fibV, hI, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
      ← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_one_iff]
    exact ⟨-1, by push_cast; ring⟩
  have hC : (relabel.trans (Equiv.prodCongr 1 (Equiv.neg (Fin 3)))).trans relabel.symm = suConj :=
    Equiv.ext (by decide)
  have h := ((fibSC_isModularData.kronecker z3S_isModularData).submatrix
    (e := relabel)).smul_twist hu
  rw [hphase, hC, ← suS_eq] at h
  rw [suTdiag_eq]
  exact h

/-- `S` is symmetric. -/
theorem suS_transpose : suSᵀ = suS := suS_isModularData.symm

/-- **`S` is unitary.** -/
theorem suS_mul_conjTranspose : suS * suSᴴ = 1 := suS_isModularData.unitary

/-- No entry of the vacuum row vanishes, so the quotients in the Verlinde formula are true
quotients. -/
theorem suS_vacuum_ne (l : Fin 6) : suS 0 l ≠ 0 := suS_isModularData.vacuum_ne l

/-- **`S² = C`**, the permutation matrix of the charge conjugation `su3k2Conj`: it exchanges
fundamental with antifundamental and sym with sym-bar, and fixes vacuum and adjoint. -/
theorem suS_sq (i j : Fin 6) :
    (suS * suS) i j = if su3k2Conj (suObj i) = suObj j then 1 else 0 := by
  rw [suS_isModularData.sq]
  simp only [← suObj_suConj, suObj_bijective.injective.eq_iff]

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
theorem suS_mul_suT_pow_three : (suS * suT) ^ 3 = suS ^ 2 :=
  suS_isModularData.modular_rel.trans (one_smul _ _)

end SKEFTHawking.SU3k2
