import Mathlib

/-!
# The contact term of a uniform tetrad of any shape

A fermion interaction written in the composite coframe `Θ` (a `4 × 4` matrix of bilinears) becomes a
kinetic term `Σ λᵢⱼ Θᵢⱼ` for a coefficient `λ`, plus a contact term in `λ`. The contact term is fixed
by the interaction. This module treats the two interactions in use.

**The eight-fermion term `G det Θ`** (Diakonov, arXiv:1109.0091; Wetterich, arXiv:hep-th/0307145).
The auxiliary field `e` stands for the composite and `λ` is its multiplier, so the contact term is the
stationary value in `e` of `G det e - Σ λᵢⱼ eᵢⱼ`.
* `hasDerivAt_contactFn_zero` : it is stationary at `λ = G adj(e)ᵀ`.
* `contactFn_kineticCoeff` : the value there is `-(n - 1) G det e`.
* `contactFn_cubed` : for `n = 4` its cube is `-27 det λ / G`. It is a function of `det λ` alone
  (`contactFn_eq_of_det_eq`), so a shear that keeps the volume costs nothing in it.
* `contactFn_stationary_value` : this holds for every `λ` with `det λ ≠ 0`. A stationary `e` exists,
  and `λ` fixes the value.
* `contactFn_ne_sqrt_abs_det` : it is never a multiple of `|det λ|^(1/2)`.

**The four-fermion term `-g Σ Θᵢⱼ²`.** The contact term is a quadratic form in `λ`.
* `quadraticForm_eq_trace` : if it is unchanged by independent rotations of the two indices, it is
  `c tr(λᵀ λ)`.
* `quadraticForm_eq_zero_of_volume` : if it is unchanged by volume-preserving linear changes of the
  coordinates, it is zero. A four-fermion term of this kind therefore needs a fixed metric.
* `not_sqrt_abs_det` : it is never a nonzero multiple of `|det λ|^(1/2)`.

**A contact term that depends on the volume, next to the fermion loop at a fixed cutoff.**
* `volumePotential_le_isotropic`, `volumePotential_lt_isotropic` : with `λ = diag(d)`, the potential
  is highest at the isotropic point of each volume. So `|det λ|^(1/2) / (2G)` and the eight-fermion
  contact term both make a shear lower this function.

Uniform fields only. For the eight-fermion term the stationary point is a saddle in `(e, λ)`. The
sign of the cost of a shear in `λ` is therefore not by itself a statement about stability. The
Grassmann integral that leads to `G det e - Σ λᵢⱼ eᵢⱼ` is not formalized here. The Gaussian identity
for the four-fermion term on the lattice is `GaussianGrassmannAuxiliary.local_coframe_eq7`.
-/

namespace SKEFTHawking.ADW.TetradContactTerm

open Matrix MeasureTheory

/-! ## The eight-fermion term -/

section Determinant

variable {n : ℕ}

/-- The function of the composite `e` whose stationary value is the contact term of `G det Θ`. -/
def contactFn (G : ℝ) (l e : Matrix (Fin n) (Fin n) ℝ) : ℝ := G * e.det - (lᵀ * e).trace

/-- The coefficient of the kinetic term at composite `e`, the matrix of cofactors times `G`. For
invertible `e` it is `G det(e) (e⁻¹)ᵀ`. -/
def kineticCoeff (G : ℝ) (e : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  G • e.adjugateᵀ

theorem kineticCoeff_eq_inv (G : ℝ) {e : Matrix (Fin n) (Fin n) ℝ} (he : e.det ≠ 0) :
    kineticCoeff G e = (G * e.det) • (e⁻¹)ᵀ := by
  rw [kineticCoeff, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.transpose_smul, smul_smul,
    mul_assoc, mul_inv_cancel₀ he, mul_one]

/-- The derivative of the determinant at an invertible matrix. -/
theorem hasDerivAt_det_add_smul {e : Matrix (Fin n) (Fin n) ℝ} (he : e.det ≠ 0)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => (e + t • H).det) (e.adjugate * H).trace 0 := by
  have h1 : ∀ t : ℝ, (e + t • H).det = e.det * (1 + t • (e⁻¹ * H)).det := by
    intro t
    rw [← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ he.isUnit, Matrix.one_mul]
  have h2 : (e.adjugate * H).trace = e.det * (e⁻¹ * H).trace := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      mul_inv_cancel_left₀ he]
  rw [funext h1, h2]
  refine HasDerivAt.const_mul _ ?_
  have h3 := ((Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • (e⁻¹ * H).map Polynomial.C)).hasDerivAt
    (0 : ℝ))
  rw [Matrix.derivative_det_one_add_X_smul] at h3
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  show (1 + t • (e⁻¹ * H)).det = Polynomial.eval t _
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  generalize e⁻¹ * H = M
  ext i j
  have hM : Polynomial.eval t ((Polynomial.X : Polynomial ℝ) * Polynomial.C (M i j)) = t * M i j := by
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  by_cases hij : i = j
  · subst hij
    simpa using hM.symm
  · simpa [hij] using hM.symm

/-- **Stationarity.** At `l = G adj(e)ᵀ` the function is stationary in `e`, in every direction. -/
theorem hasDerivAt_contactFn_zero (G : ℝ) {e : Matrix (Fin n) (Fin n) ℝ} (he : e.det ≠ 0)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => contactFn G (kineticCoeff G e) (e + t • H)) 0 0 := by
  have h1 := (hasDerivAt_det_add_smul he H).const_mul G
  have h2 : HasDerivAt (fun t : ℝ => ((kineticCoeff G e)ᵀ * (e + t • H)).trace)
      (G * (e.adjugate * H).trace) 0 := by
    have h : ∀ t : ℝ, ((kineticCoeff G e)ᵀ * (e + t • H)).trace
        = G * (e.adjugate * e).trace + t * (G * (e.adjugate * H).trace) := by
      intro t
      simp only [kineticCoeff, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
        Matrix.mul_add, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
    rw [funext h]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (G * (e.adjugate * H).trace)).const_add
      (G * (e.adjugate * e).trace)
  have h3 := h1.sub h2
  rw [sub_self] at h3
  exact h3

/-- **The contact term of the eight-fermion interaction**, in terms of the composite. -/
theorem contactFn_kineticCoeff (G : ℝ) (e : Matrix (Fin n) (Fin n) ℝ) :
    contactFn G (kineticCoeff G e) e = -((n : ℝ) - 1) * (G * e.det) := by
  simp only [contactFn, kineticCoeff, Matrix.transpose_smul, Matrix.transpose_transpose,
    Matrix.smul_mul, Matrix.adjugate_mul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul]
  ring

theorem det_kineticCoeff (G : ℝ) (e : Matrix (Fin n) (Fin n) ℝ) :
    (kineticCoeff G e).det = G ^ n * e.det ^ (n - 1) := by
  rw [kineticCoeff, Matrix.det_smul, Matrix.det_transpose, Matrix.det_adjugate, Fintype.card_fin]

/-- **In four dimensions the contact term is `-3 (det λ / G)^(1/3)`**, written without a root. -/
theorem contactFn_cubed {G : ℝ} (hG : G ≠ 0) (e : Matrix (Fin 4) (Fin 4) ℝ) :
    contactFn G (kineticCoeff G e) e ^ 3 = -27 * ((kineticCoeff G e).det / G) := by
  rw [contactFn_kineticCoeff, det_kineticCoeff]
  field_simp
  norm_num

/-- The contact term depends on the kinetic coefficient only through its determinant. -/
theorem contactFn_eq_of_det_eq {G : ℝ} (hG : G ≠ 0) {e e' : Matrix (Fin 4) (Fin 4) ℝ}
    (h : (kineticCoeff G e).det = (kineticCoeff G e').det) :
    contactFn G (kineticCoeff G e) e = contactFn G (kineticCoeff G e') e' := by
  refine (Odd.strictMono_pow (by decide : Odd 3)).injective ?_
  show _ ^ 3 = _ ^ 3
  rw [contactFn_cubed hG, contactFn_cubed hG, h]

/-- **Every invertible coefficient is reached.** For `G ≠ 0` and `det l ≠ 0` there is an invertible
composite whose kinetic coefficient is `l`. The sign of `det l` does not matter in four dimensions. -/
theorem exists_kineticCoeff_eq {G : ℝ} (hG : G ≠ 0) {l : Matrix (Fin 4) (Fin 4) ℝ}
    (hl : l.det ≠ 0) : ∃ e : Matrix (Fin 4) (Fin 4) ℝ, e.det ≠ 0 ∧ kineticCoeff G e = l := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r ^ 3 = l.det / G ^ 4 := by
    obtain ⟨r, hr⟩ := IsRealClosed.exists_eq_pow_of_odd (l.det / G ^ 4) (by decide : Odd 3)
    exact ⟨r, hr.symm⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact div_ne_zero hl (pow_ne_zero 4 hG) (by rw [← hr]; norm_num)
  have hdet : ((G * r) • (l⁻¹)ᵀ).det = r := by
    rw [Matrix.det_smul, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      Fintype.card_fin]
    have h : l.det = r ^ 3 * G ^ 4 := by rw [hr]; field_simp
    rw [h]
    field_simp
  refine ⟨(G * r) • (l⁻¹)ᵀ, by rwa [hdet], ?_⟩
  rw [kineticCoeff_eq_inv G (by rwa [hdet]), hdet]
  have h : ((G * r) • (l⁻¹)ᵀ)⁻¹ = (G * r)⁻¹ • lᵀ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (mul_ne_zero hG hr0), one_smul,
      ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hl.isUnit, Matrix.transpose_one]
  rw [h, Matrix.transpose_smul, Matrix.transpose_transpose, smul_smul,
    mul_inv_cancel₀ (mul_ne_zero hG hr0), one_smul]

/-- **The stationary coefficient is unique.** If `contactFn G l` is stationary at an invertible `e`,
then `l` is the kinetic coefficient of `e`. -/
theorem eq_kineticCoeff_of_stationary {G : ℝ} {l e : Matrix (Fin n) (Fin n) ℝ} (he : e.det ≠ 0)
    (h : ∀ H, HasDerivAt (fun t : ℝ => contactFn G l (e + t • H)) 0 0) : l = kineticCoeff G e := by
  have key : ∀ H, ((kineticCoeff G e - l)ᵀ * H).trace = 0 := by
    intro H
    have h1 := (h H).sub (hasDerivAt_contactFn_zero G he H)
    have h2 : ((fun t : ℝ => contactFn G l (e + t • H)) -
        fun t : ℝ => contactFn G (kineticCoeff G e) (e + t • H))
        = fun t : ℝ => ((kineticCoeff G e - l)ᵀ * e).trace
            + t * ((kineticCoeff G e - l)ᵀ * H).trace := by
      funext t
      simp only [Pi.sub_apply, contactFn, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      ring
    rw [h2] at h1
    have h3 := ((hasDerivAt_id (0 : ℝ)).mul_const ((kineticCoeff G e - l)ᵀ * H).trace).const_add
      ((kineticCoeff G e - l)ᵀ * e).trace
    simpa using h3.unique h1
  have h0 := key (kineticCoeff G e - l)
  have h4 : ((kineticCoeff G e - l)ᵀ * (kineticCoeff G e - l)).trace
      = ∑ j, ∑ i, (kineticCoeff G e - l) i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [h4, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _] at h0
  refine (sub_eq_zero.1 ?_).symm
  ext i j
  have h5 := h0 j (Finset.mem_univ j)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h5
  simpa using h5 i (Finset.mem_univ i)

/-- **The contact term as a function of the kinetic coefficient.** For `G ≠ 0` and every `l` with
`det l ≠ 0` there is a stationary composite, and at every invertible stationary composite the value
`v` satisfies `v³ = -27 det l / G`. -/
theorem contactFn_stationary_value {G : ℝ} (hG : G ≠ 0) {l : Matrix (Fin 4) (Fin 4) ℝ}
    (hl : l.det ≠ 0) :
    (∃ e : Matrix (Fin 4) (Fin 4) ℝ, e.det ≠ 0 ∧
      ∀ H, HasDerivAt (fun t : ℝ => contactFn G l (e + t • H)) 0 0) ∧
    ∀ e : Matrix (Fin 4) (Fin 4) ℝ, e.det ≠ 0 →
      (∀ H, HasDerivAt (fun t : ℝ => contactFn G l (e + t • H)) 0 0) →
        contactFn G l e ^ 3 = -27 * (l.det / G) := by
  refine ⟨?_, fun e he h => ?_⟩
  · obtain ⟨e, he, rfl⟩ := exists_kineticCoeff_eq hG hl
    exact ⟨e, he, hasDerivAt_contactFn_zero G he⟩
  · rw [eq_kineticCoeff_of_stationary he h, contactFn_cubed hG]

/-- **`|det λ|^(1/2)` is not the contact term of the eight-fermion interaction**, for any factor `c`.
`not_sqrt_abs_det` is the same statement for a four-fermion interaction. -/
theorem contactFn_ne_sqrt_abs_det {G : ℝ} (hG : G ≠ 0) (c : ℝ) :
    ¬ ∀ e : Matrix (Fin 4) (Fin 4) ℝ,
      contactFn G (kineticCoeff G e) e = c * √|(kineticCoeff G e).det| := by
  intro h
  have h1 := h 1
  have h2 := h ((2 : ℝ) • 1)
  rw [contactFn_kineticCoeff, det_kineticCoeff, Matrix.det_one] at h1
  rw [contactFn_kineticCoeff, det_kineticCoeff, Matrix.det_smul, Matrix.det_one,
    Fintype.card_fin] at h2
  have e1 : √|G ^ 4 * 1 ^ (4 - 1)| = G ^ 2 := by
    rw [show G ^ 4 * 1 ^ (4 - 1) = (G ^ 2) ^ 2 by ring, abs_of_nonneg (sq_nonneg _),
      Real.sqrt_sq (sq_nonneg _)]
  have e2 : √|G ^ 4 * ((2 : ℝ) ^ 4 * 1) ^ (4 - 1)| = 64 * G ^ 2 := by
    rw [show G ^ 4 * ((2 : ℝ) ^ 4 * 1) ^ (4 - 1) = (64 * G ^ 2) ^ 2 by norm_num; ring,
      abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [e1] at h1
  rw [e2] at h2
  norm_num at h1 h2
  exact hG (by linarith)

end Determinant

/-! ## The four-fermion term -/

section Quadratic

variable (Q : QuadraticForm ℝ (Matrix (Fin 4) (Fin 4) ℝ))

/-- The value of a quadratic form from its values on pairs of matrix units. -/
theorem two_mul_eq_sum_polar (e : Matrix (Fin 4) (Fin 4) ℝ) :
    2 * Q e = ∑ i, ∑ j, ∑ k, ∑ l,
      e i j * (e k l * QuadraticMap.polar Q (Matrix.single i j 1) (Matrix.single k l 1)) := by
  have h : ∀ x : Matrix (Fin 4) (Fin 4) ℝ, x = ∑ i, ∑ j, x i j • Matrix.single i j (1 : ℝ) := by
    intro x
    conv_lhs => rw [Matrix.matrix_eq_sum_single x]
    simp [Matrix.smul_single]
  have h2 : 2 * Q e = Q.polarBilin e e := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul, two_mul]
  rw [h2]
  conv_lhs => rw [h e]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    QuadraticMap.polarBilin_apply_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [QuadraticMap.polar_comm]

/-- **A four-fermion contact term cannot be covariant.** A quadratic form in the coefficient that is
unchanged by every volume-preserving linear change of the coordinates is zero. -/
theorem quadraticForm_eq_zero_of_volume
    (h : ∀ e A : Matrix (Fin 4) (Fin 4) ℝ, A.det = 1 → Q (e * A) = Q e) : Q = 0 := by
  have key : ∀ (m : Fin 4) (x : Matrix (Fin 4) (Fin 4) ℝ), (∀ i, x i m = 0) → Q x = 0 := by
    intro m x hx
    set d : Fin 4 → ℝ := fun j => if j = m then 1 / 8 else 2 with hd
    have hdet : (Matrix.diagonal d).det = 1 := by
      rw [Matrix.det_diagonal, Fin.prod_univ_four]
      fin_cases m <;> norm_num [hd]
    have hx2 : x * Matrix.diagonal d = (2 : ℝ) • x := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm]
      by_cases hj : j = m
      · subst hj; simp [hx]
      · simp [hd, hj]
    have h1 := h x _ hdet
    rw [hx2, QuadraticMap.map_smul, smul_eq_mul] at h1
    linarith
  have hpol : ∀ i j k l : Fin 4,
      QuadraticMap.polar Q (Matrix.single i j 1) (Matrix.single k l 1) = 0 := by
    intro i j k l
    obtain ⟨m, hj, hl⟩ : ∃ m : Fin 4, j ≠ m ∧ l ≠ m := by revert j l; decide
    have h1 : ∀ a, Matrix.single i j (1 : ℝ) a m = 0 := fun a => by simp [Matrix.single, hj]
    have h2 : ∀ a, Matrix.single k l (1 : ℝ) a m = 0 := fun a => by simp [Matrix.single, hl]
    rw [QuadraticMap.polar, key m _ h1, key m _ h2,
      key m _ fun a => by rw [Matrix.add_apply, h1, h2, add_zero]]
    ring
  ext e
  have := two_mul_eq_sum_polar Q e
  simp only [hpol, mul_zero, Finset.sum_const_zero] at this
  simpa using this

/-- **The four-fermion contact term is `c tr(λᵀ λ)`** if it is unchanged by independent rotations of
the internal index and of the coordinate index. -/
theorem quadraticForm_eq_trace
    (hL : ∀ e R : Matrix (Fin 4) (Fin 4) ℝ, Rᵀ * R = 1 → R.det = 1 → Q (R * e) = Q e)
    (hR : ∀ e R : Matrix (Fin 4) (Fin 4) ℝ, Rᵀ * R = 1 → R.det = 1 → Q (e * R) = Q e)
    (e : Matrix (Fin 4) (Fin 4) ℝ) :
    Q e = Q (Matrix.single 0 0 1) * (eᵀ * e).trace := by
  -- reflections of two axes
  have hs : ∀ a b : Fin 4, a ≠ b → ∃ s : Fin 4 → ℝ, (Matrix.diagonal s)ᵀ * Matrix.diagonal s = 1 ∧
      (Matrix.diagonal s).det = 1 ∧ s a = -1 ∧ s b = 1 := by
    intro a b hab
    obtain ⟨m, hma, hmb⟩ : ∃ m : Fin 4, m ≠ a ∧ m ≠ b := by revert a b; decide
    refine ⟨fun j => if j = a ∨ j = m then -1 else 1, ?_, ?_, by simp, ?_⟩
    · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      ext j
      split_ifs <;> norm_num
    · rw [Matrix.det_diagonal, Fin.prod_univ_four]
      revert a b m
      intro a b _ m hma _
      fin_cases a <;> fin_cases m <;> first | exact absurd rfl hma | simp
    · simp [hab.symm, hmb.symm]
  have hpolL : ∀ (x y R : Matrix (Fin 4) (Fin 4) ℝ), Rᵀ * R = 1 → R.det = 1 →
      QuadraticMap.polar Q (R * x) (R * y) = QuadraticMap.polar Q x y := by
    intro x y R h1 h2
    simp only [QuadraticMap.polar, ← Matrix.mul_add, hL _ R h1 h2]
  have hpolR : ∀ (x y R : Matrix (Fin 4) (Fin 4) ℝ), Rᵀ * R = 1 → R.det = 1 →
      QuadraticMap.polar Q (x * R) (y * R) = QuadraticMap.polar Q x y := by
    intro x y R h1 h2
    simp only [QuadraticMap.polar, ← Matrix.add_mul, hR _ R h1 h2]
  have hoff : ∀ i j k l : Fin 4, (i, j) ≠ (k, l) →
      QuadraticMap.polar Q (Matrix.single i j 1) (Matrix.single k l 1) = 0 := by
    intro i j k l hne
    by_cases hjl : j = l
    · have hik : i ≠ k := fun h => hne (by rw [h, hjl])
      obtain ⟨s, h1, h2, h3, h4⟩ := hs i k hik
      have h := hpolL (Matrix.single i j 1) (Matrix.single k l 1) _ h1 h2
      have e1 : Matrix.diagonal s * Matrix.single i j (1 : ℝ) = -Matrix.single i j 1 := by
        ext a b
        by_cases ha : i = a
        · subst ha; simp [Matrix.diagonal_mul, Matrix.single_apply, h3, neg_ite]
        · simp [Matrix.diagonal_mul, ha]
      have e2 : Matrix.diagonal s * Matrix.single k l (1 : ℝ) = Matrix.single k l 1 := by
        ext a b
        by_cases ha : k = a
        · subst ha; simp [Matrix.diagonal_mul, Matrix.single_apply, h4]
        · simp [Matrix.diagonal_mul, ha]
      rw [e1, e2, QuadraticMap.polar_neg_left] at h
      linarith
    · obtain ⟨s, h1, h2, h3, h4⟩ := hs j l hjl
      have h := hpolR (Matrix.single i j 1) (Matrix.single k l 1) _ h1 h2
      have e1 : Matrix.single i j (1 : ℝ) * Matrix.diagonal s = -Matrix.single i j 1 := by
        ext a b
        by_cases hb : j = b
        · subst hb; simp [Matrix.mul_diagonal, Matrix.single_apply, h3, neg_ite]
        · simp [Matrix.mul_diagonal, hb]
      have e2 : Matrix.single k l (1 : ℝ) * Matrix.diagonal s = Matrix.single k l 1 := by
        ext a b
        by_cases hb : l = b
        · subst hb; simp [Matrix.mul_diagonal, Matrix.single_apply, h4]
        · simp [Matrix.mul_diagonal, hb]
      rw [e1, e2, QuadraticMap.polar_neg_left] at h
      linarith
  -- even permutations move any axis to any other
  have hP : ∀ a : Fin 4, ∃ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 ∧ σ 0 = a := by decide
  have hPm : ∀ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 →
      (σ.permMatrix ℝ)ᵀ * σ.permMatrix ℝ = 1 ∧ (σ.permMatrix ℝ).det = 1 := by
    intro σ hσ
    refine ⟨?_, by rw [Matrix.det_permutation, hσ]; simp⟩
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  have hdiag : ∀ i j : Fin 4, Q (Matrix.single i j 1) = Q (Matrix.single 0 0 1) := by
    intro i j
    obtain ⟨σ, hσ, hσj⟩ := hP j
    obtain ⟨τ, hτ, hτi⟩ := hP i
    have h1 := hR (Matrix.single 0 0 1) _ (hPm σ hσ).1 (hPm σ hσ).2
    have h2 := hL (Matrix.single 0 j 1) (τ⁻¹.permMatrix ℝ) (hPm τ⁻¹ (by simpa using hτ)).1
      (hPm τ⁻¹ (by simpa using hτ)).2
    have e1 : Matrix.single 0 0 (1 : ℝ) * σ.permMatrix ℝ = Matrix.single 0 j 1 := by
      ext a b
      rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin 4) (fun x _ hx => by
        simp [hx.symm]) (by simp)]
      by_cases ha : 0 = a <;>
        simp [Matrix.single_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, ← hσj, ha]
    have e2 : τ⁻¹.permMatrix ℝ * Matrix.single 0 j (1 : ℝ) = Matrix.single i j 1 := by
      ext a b
      rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin 4) (fun x _ hx => by
        simp [hx.symm]) (by simp)]
      by_cases ha : a = τ 0
      · subst ha
        simp [Matrix.single_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, ← hτi]
      · have ha' : ¬ τ.symm a = 0 := fun h => ha (by rw [← h, Equiv.apply_symm_apply])
        have ha'' : ¬ τ 0 = a := fun h => ha h.symm
        simp [Matrix.single_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, ← hτi, ha', ha'']
    rw [e1] at h1
    rw [e2] at h2
    rw [h2, h1]
  have h2 := two_mul_eq_sum_polar Q e
  have h3 : ∀ i j, ∑ k, ∑ l, e i j * (e k l *
      QuadraticMap.polar Q (Matrix.single i j 1) (Matrix.single k l 1))
      = 2 * (Q (Matrix.single 0 0 1) * e i j ^ 2) := by
    intro i j
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · rw [QuadraticMap.polar_self, hdiag, two_smul]; ring
    · intro l _ hl
      rw [hoff i j i l (by simp [hl.symm]), mul_zero, mul_zero]
    · simp
    · intro k _ hk
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [hoff i j k l (by simp [hk.symm]), mul_zero, mul_zero]
    · simp
  simp only [h3] at h2
  have h4 : (eᵀ * e).trace = ∑ i, ∑ j, e i j ^ 2 := by
    rw [Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have h5 : 2 * Q e = 2 * (Q (Matrix.single 0 0 1) * ∑ i, ∑ j, e i j ^ 2) := by
    rw [h2]
    simp only [Finset.mul_sum]
  rw [h4]
  linarith

/-- **`|det λ|^(1/2)` is not the contact term of a four-fermion interaction.** -/
theorem not_sqrt_abs_det {c : ℝ} (hc : c ≠ 0) : ¬ ∀ e, Q e = c * √|e.det| := by
  intro h
  set x : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 1, 0, 0]
  set y : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![0, 0, 1, 1]
  have hx : Q x = 0 := by rw [h]; simp [x, Matrix.det_diagonal, Fin.prod_univ_four]
  have hy : Q y = 0 := by rw [h]; simp [y, Matrix.det_diagonal, Fin.prod_univ_four]
  have h1 : Q (x + y) = c := by
    rw [h]; simp [x, y, Matrix.diagonal_add, Matrix.det_diagonal, Fin.prod_univ_four]
  have h2 : Q (x + -y) = c := by
    rw [h, ← sub_eq_add_neg]
    simp [x, y, Matrix.diagonal_sub, Matrix.det_diagonal, Fin.prod_univ_four]
  have h3 := QuadraticMap.polar_neg_right Q x y
  simp only [QuadraticMap.polar, QuadraticMap.map_neg, hx, hy, h1, h2] at h3
  exact hc (by linarith)

end Quadratic

/-! ## A contact term that depends on the volume, next to the loop at a fixed cutoff -/

section Loop

/-- `log` of a weighted mean is at least the weighted mean of `log`, strictly so if two different
values both have weight. -/
theorem sum_mul_log_le {w x : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hx : ∀ i, 0 < x i) :
    ∑ i, w i * Real.log (x i) ≤ Real.log (∑ i, w i * x i) ∧
      ∀ i j, 0 < w i → 0 < w j → x i ≠ x j →
        ∑ i, w i * Real.log (x i) < Real.log (∑ i, w i * x i) := by
  set S := ∑ i, w i * x i with hS
  have hS0 : 0 < S := by
    obtain ⟨k, hk⟩ : ∃ k, 0 < w k := by
      by_contra hcon
      push Not at hcon
      linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hcon i]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (hx i).le)
      ⟨k, Finset.mem_univ k, mul_pos hk (hx k)⟩
  have hsum : ∑ i, w i * (Real.log S + (x i / S - 1)) = Real.log S := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      mul_one, hw1, one_mul]
    simp only [← mul_div_assoc, ← Finset.sum_div, ← hS, div_self hS0.ne']
    ring
  have hterm : ∀ i, w i * Real.log (x i) ≤ w i * (Real.log S + (x i / S - 1)) := by
    intro i
    have h := Real.log_le_sub_one_of_pos (div_pos (hx i) hS0)
    rw [Real.log_div (hx i).ne' hS0.ne'] at h
    exact mul_le_mul_of_nonneg_left (by linarith) (hw i)
  refine ⟨(Finset.sum_le_sum fun i _ => hterm i).trans hsum.le, fun i j hi hj hij => ?_⟩
  have hlt : ∀ k, 0 < w k → x k ≠ S →
      ∑ i, w i * Real.log (x i) < Real.log S := by
    intro k hk hkS
    have h := Real.log_lt_sub_one_of_pos (div_pos (hx k) hS0)
      (fun h => hkS ((div_eq_one_iff_eq hS0.ne').1 h))
    rw [Real.log_div (hx k).ne' hS0.ne'] at h
    exact (Finset.sum_lt_sum (fun i _ => hterm i) ⟨k, Finset.mem_univ k,
      mul_lt_mul_of_pos_left (by linarith) hk⟩).trans_eq hsum
  by_cases hiS : x i = S
  · exact hlt j hj fun h => hij (hiS.trans h.symm)
  · exact hlt i hi hiS

variable (μ : Measure (Fin 4 → ℝ))

/-- The potential of the coefficient `diag(d)`: a contact term `f (∏ dᵢ)` that depends on the volume
only, and the fermion loop `-(b/2) ⟨log |p̂ λ|²⟩` with a cutoff on `p` that does not depend on `d`. -/
noncomputable def volumePotential (f : ℝ → ℝ) (b : ℝ) (d : Fin 4 → ℝ) : ℝ :=
  f (∏ i, d i) - b / 2 * ∫ p, Real.log (∑ i, p i ^ 2 * d i ^ 2) ∂μ

variable {μ} [IsProbabilityMeasure μ]

theorem integrable_log_sum (hunit : ∀ᵐ p ∂μ, ∑ i, p i ^ 2 = 1) {d : Fin 4 → ℝ} (hd : ∀ i, 0 < d i) :
    Integrable (fun p : Fin 4 → ℝ => Real.log (∑ i, p i ^ 2 * d i ^ 2)) μ := by
  refine Integrable.of_bound (C := ∑ i, d i ^ 2 + ∑ i, |Real.log (d i ^ 2)|)
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [hunit] with p hp
  have hp1 : ∀ i, p i ^ 2 ≤ 1 := fun i =>
    hp ▸ Finset.single_le_sum (fun k _ => sq_nonneg (p k)) (Finset.mem_univ i)
  have h1 := (sum_mul_log_le (fun i => sq_nonneg (p i)) hp fun i => pow_pos (hd i) 2).1
  have hpos : 0 < ∑ i, p i ^ 2 * d i ^ 2 := by
    obtain ⟨k, hk⟩ : ∃ k, 0 < p k ^ 2 := by
      by_contra hcon
      push Not at hcon
      linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hcon i]
    exact Finset.sum_pos' (fun i _ => by positivity)
      ⟨k, Finset.mem_univ k, mul_pos hk (pow_pos (hd k) 2)⟩
  have h2 := Real.log_le_sub_one_of_pos hpos
  have h3 : ∑ i, p i ^ 2 * d i ^ 2 ≤ ∑ i, d i ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (hp1 i)
  have h4 : -∑ i, |Real.log (d i ^ 2)| ≤ ∑ i, p i ^ 2 * Real.log (d i ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h5 := neg_abs_le (Real.log (d i ^ 2))
    nlinarith [hp1 i, sq_nonneg (p i), abs_nonneg (Real.log (d i ^ 2))]
  have h6 : 0 ≤ ∑ i, |Real.log (d i ^ 2)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h7 : 0 ≤ ∑ i, d i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem integral_sum_log (hsecond : ∀ i, ∫ p, p i ^ 2 ∂μ = 1 / 4)
    (hunit : ∀ᵐ p ∂μ, ∑ i, p i ^ 2 = 1) (d : Fin 4 → ℝ) :
    Integrable (fun p : Fin 4 → ℝ => ∑ i, p i ^ 2 * Real.log (d i ^ 2)) μ ∧
      ∫ p, ∑ i, p i ^ 2 * Real.log (d i ^ 2) ∂μ = 1 / 4 * ∑ i, Real.log (d i ^ 2) := by
  have hint : ∀ i, Integrable (fun p : Fin 4 → ℝ => p i ^ 2 * Real.log (d i ^ 2)) μ := by
    intro i
    have hm : Measurable fun p : Fin 4 → ℝ => p i ^ 2 := (measurable_pi_apply i).pow_const 2
    refine Integrable.mul_const (Integrable.of_bound hm.aestronglyMeasurable 1 ?_) _
    filter_upwards [hunit] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hp ▸ Finset.single_le_sum (fun k _ => sq_nonneg (p k)) (Finset.mem_univ i)
  refine ⟨integrable_finsetSum _ fun i _ => hint i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hint i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_mul_const, hsecond]

theorem volumePotential_isotropic (hunit : ∀ᵐ p ∂μ, ∑ i, p i ^ 2 = 1) (f : ℝ → ℝ) (b : ℝ)
    {d : Fin 4 → ℝ} (hd : ∀ i, 0 < d i) {C : ℝ} (hvol : C ^ 4 = ∏ i, d i) :
    volumePotential μ f b (fun _ => C)
      = f (∏ i, d i) - b / 2 * (1 / 4 * ∑ i, Real.log (d i ^ 2)) := by
  have h1 : ∫ p, Real.log (∑ i, p i ^ 2 * C ^ 2) ∂μ = Real.log (C ^ 2) := by
    rw [integral_congr_ae (g := fun _ => Real.log (C ^ 2))]
    · simp
    · filter_upwards [hunit] with p hp
      rw [← Finset.sum_mul, hp, one_mul]
  have h2 : 1 / 4 * ∑ i, Real.log (d i ^ 2) = Real.log (C ^ 2) := by
    have h3 : ∑ i, Real.log (d i ^ 2) = 2 * Real.log (∏ i, d i) := by
      rw [Real.log_prod fun i _ => (hd i).ne', Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.log_pow]; norm_num
    rw [h3, ← hvol, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [volumePotential, h1, h2]
  simp [hvol]

/-- **With a contact term that depends on the volume only, no diagonal shape is above the isotropic
one of the same volume.** The hypotheses on `μ` hold for the uniform average over directions. -/
theorem volumePotential_le_isotropic (hsecond : ∀ i, ∫ p, p i ^ 2 ∂μ = 1 / 4)
    (hunit : ∀ᵐ p ∂μ, ∑ i, p i ^ 2 = 1) (f : ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b) {d : Fin 4 → ℝ}
    (hd : ∀ i, 0 < d i) {C : ℝ} (hvol : C ^ 4 = ∏ i, d i) :
    volumePotential μ f b d ≤ volumePotential μ f b fun _ => C := by
  obtain ⟨hi, he⟩ := integral_sum_log hsecond hunit d
  rw [volumePotential_isotropic hunit f b hd hvol, volumePotential, ← he]
  have h := integral_mono_ae hi (integrable_log_sum hunit hd) (by
    filter_upwards [hunit] with p hp
    exact (sum_mul_log_le (fun i => sq_nonneg (p i)) hp fun i => pow_pos (hd i) 2).1)
  linarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ b / 2)]

/-- **A shear lowers this potential**, if two different entries are both seen by a set of directions of
positive measure, as for the uniform average. -/
theorem volumePotential_lt_isotropic (hsecond : ∀ i, ∫ p, p i ^ 2 ∂μ = 1 / 4)
    (hunit : ∀ᵐ p ∂μ, ∑ i, p i ^ 2 = 1) (f : ℝ → ℝ) {b : ℝ} (hb : 0 < b) {d : Fin 4 → ℝ}
    (hd : ∀ i, 0 < d i) {C : ℝ} (hvol : C ^ 4 = ∏ i, d i) {i j : Fin 4} (hij : d i ≠ d j)
    (hμ : μ {p | p i ≠ 0 ∧ p j ≠ 0} ≠ 0) :
    volumePotential μ f b d < volumePotential μ f b fun _ => C := by
  obtain ⟨hi, he⟩ := integral_sum_log hsecond hunit d
  rw [volumePotential_isotropic hunit f b hd hvol, volumePotential, ← he]
  have hle : ∀ᵐ p ∂μ, ∑ i, p i ^ 2 * Real.log (d i ^ 2) ≤ Real.log (∑ i, p i ^ 2 * d i ^ 2) := by
    filter_upwards [hunit] with p hp
    exact (sum_mul_log_le (fun i => sq_nonneg (p i)) hp fun i => pow_pos (hd i) 2).1
  have h : ∫ p, ∑ i, p i ^ 2 * Real.log (d i ^ 2) ∂μ
      < ∫ p, Real.log (∑ i, p i ^ 2 * d i ^ 2) ∂μ := by
    refine lt_of_le_of_ne (integral_mono_ae hi (integrable_log_sum hunit hd) hle) fun heq => hμ ?_
    have h0 := (integral_eq_iff_of_ae_le hi (integrable_log_sum hunit hd) hle).1 heq
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h0, hunit] with p hp0 hp hmem
    refine ((sum_mul_log_le (fun i => sq_nonneg (p i)) hp fun i => pow_pos (hd i) 2).2 i j
      (by have := hmem.1; positivity) (by have := hmem.2; positivity) ?_).ne hp0
    exact fun h => hij ((pow_left_inj₀ (hd i).le (hd j).le two_ne_zero).1 h)
  linarith [mul_lt_mul_of_pos_left h (by linarith : 0 < b / 2)]

end Loop

end SKEFTHawking.ADW.TetradContactTerm
