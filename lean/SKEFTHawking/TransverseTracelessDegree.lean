import Mathlib

/-!
# Transverse traceless polynomial tensors in three variables start at degree three

Let `h` be a symmetric `3 × 3` array of polynomials in `k₁, k₂, k₃` over a field in which `2 ≠ 0`.
In the code `k₁, k₂, k₃` are `X 0, X 1, X 2`. Call `h` transverse if `Σ_i k_i h_ij = 0` for
every `j`, and traceless if `Σ_i h_ii = 0`.

## Main results

* `coeff_eq_zero_of_degree_lt_two`: if `h` is symmetric and transverse, it has no terms of degree
  `0` or `1`.
* `coeff_eq_zero_of_degree_lt_three`: if `h` is also traceless, it has no terms of degree `2`.
* `eq_zero_of_isHomogeneous_le_one`, `eq_zero_of_isHomogeneous_le_two`: the homogeneous forms.
* `transverseQuadratic`: `|k|² δ_ij - k_i k_j` is symmetric, transverse and not zero, so the trace
  condition is needed at degree `2`.
* The hypothesis `2 ≠ 0` is needed at degree `1` and at degree `2`. If `2 = 0`, the tensor
  `transverseLinear` with zero diagonal and `h₁₂ = k₃`, `h₁₃ = k₂`, `h₂₃ = k₁` is symmetric,
  transverse, traceless and not zero (`exists_isHomogeneous_one_of_two_eq_zero`), and
  `transverseQuadratic` is traceless as well (`transverseQuadratic_trace_eq_zero_of_two_eq_zero`).
* `ttCubic`: a nonzero symmetric, transverse and traceless example of degree `3`, odd under
  `k ↦ -k`. So degree `3` is optimal.
* `exists_abs_eval_le_cube`: over `ℝ`, every entry of a symmetric transverse traceless polynomial
  tensor is `O(|k|³)` near `k = 0`. The exponent `3` is optimal: the entries of `ttCubic` are not
  `O(|k|⁴)` (`not_exists_abs_eval_ttCubic_le_pow_four`).
* `coeff_zero_eq_zero_of_transverse_vector`, `crossVector`: a transverse polynomial vector field has
  no constant term, and `a × k` is an example of degree `1`.

## Scope

This is only the finite algebra behind a proposed argument (issue #1239) that a graviton built from
local gauge-invariant fields with a bounded energy matrix would have energy of order momentum cubed.
It proves nothing about lattice models, about the energy bound itself, or about gravity. The algebra
is elementary and no novelty is claimed.
-/

namespace SKEFTHawking.TransverseTracelessDegree

open MvPolynomial

/-! ## Coefficients of the transversality equation -/

/-- The exponent of the monomial `k₁ᵃ k₂ᵇ k₃ᶜ`. -/
noncomputable def expo (a b c : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, b, c]

theorem eq_expo (m : Fin 3 →₀ ℕ) : m = expo (m 0) (m 1) (m 2) := by
  ext i; fin_cases i <;> simp [expo]

section Coefficients

variable {R : Type*} [CommRing R]

theorem coeff_X_zero_mul (a b c : ℕ) (p : MvPolynomial (Fin 3) R) :
    (X 0 * p).coeff (expo a b c) = if a = 0 then 0 else p.coeff (expo (a - 1) b c) := by
  have h : expo a b c - Finsupp.single 0 1 = expo (a - 1) b c := by
    ext i; fin_cases i <;> simp [expo]
  rw [coeff_X_mul', h]
  simp [expo]

theorem coeff_X_one_mul (a b c : ℕ) (p : MvPolynomial (Fin 3) R) :
    (X 1 * p).coeff (expo a b c) = if b = 0 then 0 else p.coeff (expo a (b - 1) c) := by
  have h : expo a b c - Finsupp.single 1 1 = expo a (b - 1) c := by
    ext i; fin_cases i <;> simp [expo]
  rw [coeff_X_mul', h]
  simp [expo]

theorem coeff_X_two_mul (a b c : ℕ) (p : MvPolynomial (Fin 3) R) :
    (X 2 * p).coeff (expo a b c) = if c = 0 then 0 else p.coeff (expo a b (c - 1)) := by
  have h : expo a b c - Finsupp.single 2 1 = expo a b (c - 1) := by
    ext i; fin_cases i <;> simp [expo]
  rw [coeff_X_mul', h]
  simp [expo]

/-- The coefficient of `k₁ᵃ k₂ᵇ k₃ᶜ` in `Σ_i k_i v_i = 0`. -/
theorem transverse_coeff {v : Fin 3 → MvPolynomial (Fin 3) R} (hv : ∑ i, X i * v i = 0)
    (a b c : ℕ) :
    (if a = 0 then 0 else (v 0).coeff (expo (a - 1) b c))
      + (if b = 0 then 0 else (v 1).coeff (expo a (b - 1) c))
      + (if c = 0 then 0 else (v 2).coeff (expo a b (c - 1))) = 0 := by
  have h := congrArg (fun p : MvPolynomial (Fin 3) R => p.coeff (expo a b c)) hv
  simpa only [Fin.sum_univ_three, AddMonoidAlgebra.coeff_add, add_apply, coeff_X_zero_mul,
    coeff_X_one_mul, coeff_X_two_mul, AddMonoidAlgebra.coeff_zero, zero_apply] using h

/-- **A transverse polynomial vector field has no constant term.** -/
theorem coeff_zero_eq_zero_of_transverse_vector {v : Fin 3 → MvPolynomial (Fin 3) R}
    (hv : ∑ i, X i * v i = 0) (i : Fin 3) : (v i).coeff 0 = 0 := by
  have t := transverse_coeff hv
  rw [eq_expo 0]
  fin_cases i
  · simpa using t 1 0 0
  · simpa using t 0 1 0
  · simpa using t 0 0 1

/-- A transverse polynomial vector field that is homogeneous of degree `0` vanishes. -/
theorem vector_eq_zero_of_isHomogeneous_zero {v : Fin 3 → MvPolynomial (Fin 3) R}
    (hhom : ∀ i, (v i).IsHomogeneous 0) (hv : ∑ i, X i * v i = 0) : v = 0 := by
  ext i m
  by_cases hm : m.degree = 0
  · rw [(Finsupp.degree_eq_zero_iff m).1 hm]
    simpa using coeff_zero_eq_zero_of_transverse_vector hv i
  · simpa using (hhom i).coeff_eq_zero hm

end Coefficients

/-! ## The low degree terms vanish -/

section Vanishing

variable {K : Type*} [Field K] {h : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K)}

/-- Degree one: the coefficients are symmetric in two indices and antisymmetric in two. -/
theorem coeff_expo_eq_zero_of_one (h2 : (2 : K) ≠ 0) (hs : h.IsSymm)
    (ht : ∀ j, ∑ i, X i * h i j = 0) {a b c : ℕ} (hd : a + b + c = 1) (i j : Fin 3) :
    (h i j).coeff (expo a b c) = 0 := by
  have t := fun j => transverse_coeff (ht j)
  have s1 : h 1 0 = h 0 1 := hs.apply 0 1
  have s2 : h 2 0 = h 0 2 := hs.apply 0 2
  have s3 : h 2 1 = h 1 2 := hs.apply 1 2
  have a1 := fun j => t j 2 0 0
  have a2 := fun j => t j 0 2 0
  have a3 := fun j => t j 0 0 2
  have a4 := fun j => t j 1 1 0
  have a5 := fun j => t j 1 0 1
  have a6 := fun j => t j 0 1 1
  clear t
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Fin.isValue, Nat.add_one_sub_one, add_zero,
    Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true,
    zero_add, s1, s2, s3, one_ne_zero, tsub_self] at a1 a2 a3 a4 a5 a6
  have : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by omega
  revert i j
  simp only [Fin.isValue, Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true, s1, s2, s3]
  rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> grind

/-- Degree two: exact linear algebra on the 36 coefficients, using the 30 transversality equations
and the 6 trace equations. -/
theorem coeff_expo_eq_zero_of_two (h2 : (2 : K) ≠ 0) (hs : h.IsSymm)
    (ht : ∀ j, ∑ i, X i * h i j = 0) (htr : h.trace = 0) {a b c : ℕ} (hd : a + b + c = 2)
    (i j : Fin 3) : (h i j).coeff (expo a b c) = 0 := by
  have t := fun j => transverse_coeff (ht j)
  have s1 : h 1 0 = h 0 1 := hs.apply 0 1
  have s2 : h 2 0 = h 0 2 := hs.apply 0 2
  have s3 : h 2 1 = h 1 2 := hs.apply 1 2
  have r := fun a b c => congrArg (fun p : MvPolynomial (Fin 3) K => p.coeff (expo a b c)) htr
  simp only [Matrix.trace_fin_three, AddMonoidAlgebra.coeff_add, add_apply,
    AddMonoidAlgebra.coeff_zero, zero_apply] at r
  have r1 := r 2 0 0
  have r2 := r 0 2 0
  have r3 := r 0 0 2
  have r4 := r 1 1 0
  have r5 := r 1 0 1
  have r6 := r 0 1 1
  have a1 := fun j => t j 3 0 0
  have a2 := fun j => t j 0 3 0
  have a3 := fun j => t j 0 0 3
  have a4 := fun j => t j 2 1 0
  have a5 := fun j => t j 2 0 1
  have a6 := fun j => t j 0 2 1
  have a7 := fun j => t j 1 2 0
  have a8 := fun j => t j 1 0 2
  have a9 := fun j => t j 0 1 2
  have a10 := fun j => t j 1 1 1
  clear t r
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Fin.isValue, Nat.add_one_sub_one, add_zero,
    Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true,
    zero_add, s1, s2, s3, one_ne_zero, tsub_self] at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  have : (a = 2 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 2 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 2) ∨
      (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 1) := by omega
  revert i j
  simp only [Fin.isValue, Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true, s1, s2, s3]
  rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> grind

/-- **A symmetric transverse polynomial tensor has no terms of degree below two.** The trace is not
restricted. -/
theorem coeff_eq_zero_of_degree_lt_two (h2 : (2 : K) ≠ 0) (hs : h.IsSymm)
    (ht : ∀ j, ∑ i, X i * h i j = 0) {m : Fin 3 →₀ ℕ} (hm : m.degree < 2) (i j : Fin 3) :
    (h i j).coeff m = 0 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hm
  obtain h0 | h1 : m 0 + m 1 + m 2 = 0 ∨ m 0 + m 1 + m 2 = 1 := by omega
  · have : m = 0 := by
      ext i; fin_cases i <;> simp <;> omega
    rw [this]
    exact coeff_zero_eq_zero_of_transverse_vector (ht j) i
  · rw [eq_expo m]
    exact coeff_expo_eq_zero_of_one h2 hs ht h1 i j

/-- **A symmetric transverse traceless polynomial tensor has no terms of degree below three.** -/
theorem coeff_eq_zero_of_degree_lt_three (h2 : (2 : K) ≠ 0) (hs : h.IsSymm)
    (ht : ∀ j, ∑ i, X i * h i j = 0) (htr : h.trace = 0) {m : Fin 3 →₀ ℕ} (hm : m.degree < 3)
    (i j : Fin 3) : (h i j).coeff m = 0 := by
  by_cases hlt : m.degree < 2
  · exact coeff_eq_zero_of_degree_lt_two h2 hs ht hlt i j
  · have h3 : m.degree = 2 := by omega
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at h3
    rw [eq_expo m]
    exact coeff_expo_eq_zero_of_two h2 hs ht htr h3 i j

/-- **Degrees zero and one:** a symmetric transverse homogeneous tensor vanishes, whatever its
trace. -/
theorem eq_zero_of_isHomogeneous_le_one (h2 : (2 : K) ≠ 0) {d : ℕ} (hd : d ≤ 1)
    (hhom : ∀ i j, (h i j).IsHomogeneous d) (hs : h.IsSymm)
    (ht : ∀ j, ∑ i, X i * h i j = 0) : h = 0 := by
  ext i j m
  by_cases hm : m.degree = d
  · simpa using coeff_eq_zero_of_degree_lt_two h2 hs ht (by omega) i j
  · simpa using (hhom i j).coeff_eq_zero hm

/-- **Degrees zero, one and two:** a symmetric transverse traceless homogeneous tensor vanishes. -/
theorem eq_zero_of_isHomogeneous_le_two (h2 : (2 : K) ≠ 0) {d : ℕ} (hd : d ≤ 2)
    (hhom : ∀ i j, (h i j).IsHomogeneous d) (hs : h.IsSymm)
    (ht : ∀ j, ∑ i, X i * h i j = 0) (htr : h.trace = 0) : h = 0 := by
  ext i j m
  by_cases hm : m.degree = d
  · simpa using coeff_eq_zero_of_degree_lt_three h2 hs ht htr (by omega) i j
  · simpa using (hhom i j).coeff_eq_zero hm

end Vanishing

/-! ## Examples -/

section Examples

variable (R : Type*) [CommRing R]

/-- The transverse tensor `|k|² δ_ij - k_i k_j` of degree two. Its trace is `2 |k|²`. -/
noncomputable def transverseQuadratic : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R) :=
  fun i j => (if i = j then ∑ l, X l ^ 2 else 0) - X i * X j

theorem transverseQuadratic_isHomogeneous (i j : Fin 3) :
    (transverseQuadratic R i j).IsHomogeneous 2 := by
  refine IsHomogeneous.sub ?_ ((isHomogeneous_X R i).mul (isHomogeneous_X R j))
  split_ifs
  · exact IsHomogeneous.sum _ _ _ fun l _ => isHomogeneous_X_pow l 2
  · exact isHomogeneous_zero _ _ _

theorem transverseQuadratic_isSymm : (transverseQuadratic R).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [transverseQuadratic, eq_comm (a := j), mul_comm (X j : MvPolynomial (Fin 3) R)]

theorem transverseQuadratic_transverse (j : Fin 3) :
    ∑ i, X i * transverseQuadratic R i j = 0 := by
  fin_cases j <;> simp [transverseQuadratic, Fin.sum_univ_three] <;> ring

theorem transverseQuadratic_trace : (transverseQuadratic R).trace = 2 * ∑ l, X l ^ 2 := by
  simp only [Matrix.trace_fin_three, transverseQuadratic, Fin.sum_univ_three, ite_true]
  ring

/-- **The hypothesis `2 ≠ 0` is needed at degree two.** If `2 = 0` in `R`, then
`transverseQuadratic` is also traceless, and it is not zero (`transverseQuadratic_ne_zero`). At
degree one the hypothesis is needed as well, see `transverseLinear`. -/
theorem transverseQuadratic_trace_eq_zero_of_two_eq_zero (h2 : (2 : R) = 0) :
    (transverseQuadratic R).trace = 0 := by
  have h : (2 : MvPolynomial (Fin 3) R) = 0 := by
    rw [← map_ofNat (C : R →+* MvPolynomial (Fin 3) R) 2, h2, map_zero]
  rw [transverseQuadratic_trace, h, zero_mul]

/-- **The trace condition is needed at degree two.** -/
theorem transverseQuadratic_ne_zero [Nontrivial R] : transverseQuadratic R ≠ 0 := by
  intro h
  have h1 := congrArg (eval ![0, 1, 0]) (congrFun (congrFun h 0) 0)
  simp [transverseQuadratic, Fin.sum_univ_three] at h1

/-- The tensor of degree one with zero diagonal and `h₁₂ = k₃`, `h₁₃ = k₂`, `h₂₃ = k₁`. It is
transverse exactly when `2 = 0` (`transverseLinear_transverse_iff`). -/
noncomputable def transverseLinear : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R) :=
  !![0, X 2, X 1; X 2, 0, X 0; X 1, X 0, 0]

/-- The entries of `transverseLinear` have degree one. -/
theorem transverseLinear_isHomogeneous (i j : Fin 3) :
    (transverseLinear R i j).IsHomogeneous 1 := by
  have hX : ∀ l : Fin 3, (X l : MvPolynomial (Fin 3) R).IsHomogeneous 1 := isHomogeneous_X R
  have h0 : (0 : MvPolynomial (Fin 3) R).IsHomogeneous 1 := isHomogeneous_zero _ _ _
  fin_cases i <;> fin_cases j <;> first | exact h0 | exact hX _

/-- `transverseLinear` is symmetric. -/
theorem transverseLinear_isSymm : (transverseLinear R).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- The diagonal of `transverseLinear` is zero, so its trace is zero. -/
theorem transverseLinear_trace : (transverseLinear R).trace = 0 := by
  simp [Matrix.trace_fin_three, transverseLinear]

/-- `transverseLinear` is not zero. -/
theorem transverseLinear_ne_zero [Nontrivial R] : transverseLinear R ≠ 0 := by
  intro h
  have h1 := congrArg (eval ![0, 0, 1]) (congrFun (congrFun h 0) 1)
  simp [transverseLinear] at h1

/-- The divergence of `transverseLinear` is `2 k₂ k₃`, `2 k₁ k₃`, `2 k₁ k₂`, so it vanishes exactly
when `2 = 0` in `R`. -/
theorem transverseLinear_transverse_iff :
    (∀ j, ∑ i, X i * transverseLinear R i j = 0) ↔ (2 : R) = 0 := by
  constructor
  · intro h
    have h1 := congrArg (eval ![0, 1, 1]) (h 0)
    simp [transverseLinear, Fin.sum_univ_three] at h1
    linear_combination h1
  · intro h2 j
    have h : (2 : MvPolynomial (Fin 3) R) = 0 := by
      rw [← map_ofNat (C : R →+* MvPolynomial (Fin 3) R) 2, h2, map_zero]
    fin_cases j <;> simp [transverseLinear, Fin.sum_univ_three]
    · linear_combination (X 1 * X 2) * h
    · linear_combination (X 0 * X 2) * h
    · linear_combination (X 0 * X 1) * h

/-- **The hypothesis `2 ≠ 0` is needed at degree one.** Over a field with `2 = 0` there is a nonzero
homogeneous tensor of degree one that is symmetric, transverse and traceless. So the hypothesis
cannot be dropped from `coeff_eq_zero_of_degree_lt_two` or `eq_zero_of_isHomogeneous_le_one`. -/
theorem exists_isHomogeneous_one_of_two_eq_zero {K : Type*} [Field K] (h2 : (2 : K) = 0) :
    ∃ h : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K),
      (∀ i j, (h i j).IsHomogeneous 1) ∧ h.IsSymm ∧ (∀ j, ∑ i, X i * h i j = 0) ∧
        h.trace = 0 ∧ h ≠ 0 :=
  ⟨transverseLinear K, transverseLinear_isHomogeneous K, transverseLinear_isSymm K,
    (transverseLinear_transverse_iff K).2 h2, transverseLinear_trace K, transverseLinear_ne_zero K⟩

/-- The field with two elements is a concrete case of
`exists_isHomogeneous_one_of_two_eq_zero`. -/
example : ∃ h : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) (ZMod 2)),
    (∀ i j, (h i j).IsHomogeneous 1) ∧ h.IsSymm ∧ (∀ j, ∑ i, X i * h i j = 0) ∧
      h.trace = 0 ∧ h ≠ 0 :=
  exists_isHomogeneous_one_of_two_eq_zero rfl

/-- The vector `u = e₃ × k`. -/
noncomputable def axialVector : Fin 3 → MvPolynomial (Fin 3) R := ![-X 1, X 0, 0]

/-- The vector `v = k × (e₃ × k) = |k|² e₃ - k₃ k`. -/
noncomputable def polarVector : Fin 3 → MvPolynomial (Fin 3) R :=
  ![-(X 0 * X 2), -(X 1 * X 2), X 0 * X 0 + X 1 * X 1]

/-- The tensor `u_i v_j + v_i u_j` with `u = e₃ × k` and `v = k × (e₃ × k)`. The vectors `u`, `v`
and `k` are mutually orthogonal, so it is transverse and traceless. It has degree three, so it is
odd under `k ↦ -k`. -/
noncomputable def ttCubic : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R) :=
  fun i j => axialVector R i * polarVector R j + polarVector R i * axialVector R j

theorem ttCubic_isHomogeneous (i j : Fin 3) : (ttCubic R i j).IsHomogeneous 3 := by
  have hX : ∀ l : Fin 3, (X l : MvPolynomial (Fin 3) R).IsHomogeneous 1 := isHomogeneous_X R
  have hu : ∀ l, (axialVector R l).IsHomogeneous 1 := by
    intro l
    fin_cases l
    · exact (hX 1).neg
    · exact hX 0
    · exact isHomogeneous_zero _ _ _
  have hv : ∀ l, (polarVector R l).IsHomogeneous 2 := by
    intro l
    fin_cases l
    · exact ((hX 0).mul (hX 2)).neg
    · exact ((hX 1).mul (hX 2)).neg
    · exact ((hX 0).mul (hX 0)).add ((hX 1).mul (hX 1))
  exact ((hu i).mul (hv j)).add ((hv i).mul (hu j))

theorem ttCubic_isSymm : (ttCubic R).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [ttCubic]
  ring

theorem ttCubic_transverse (j : Fin 3) : ∑ i, X i * ttCubic R i j = 0 := by
  fin_cases j <;> simp [ttCubic, axialVector, polarVector, Fin.sum_univ_three] <;> ring

theorem ttCubic_trace : (ttCubic R).trace = 0 := by
  simp [Matrix.trace_fin_three, ttCubic, axialVector, polarVector]
  ring

/-- **Degree three is attained.** -/
theorem ttCubic_ne_zero [Nontrivial R] : ttCubic R ≠ 0 := by
  intro h
  have h1 := congrArg (eval ![0, 1, 0]) (congrFun (congrFun h 0) 2)
  simp [ttCubic, axialVector, polarVector] at h1

/-- **Parity:** the example is odd, `h(-k) = -h(k)`. -/
theorem ttCubic_eval_neg (k : Fin 3 → R) (i j : Fin 3) :
    eval (-k) (ttCubic R i j) = -eval k (ttCubic R i j) := by
  fin_cases i <;> fin_cases j <;> simp [ttCubic, axialVector, polarVector] <;> ring

variable {R}

/-- The vector field `a × k`. -/
noncomputable def crossVector (a : Fin 3 → R) : Fin 3 → MvPolynomial (Fin 3) R :=
  ![C (a 1) * X 2 - C (a 2) * X 1, C (a 2) * X 0 - C (a 0) * X 2, C (a 0) * X 1 - C (a 1) * X 0]

theorem crossVector_isHomogeneous (a : Fin 3 → R) (i : Fin 3) :
    (crossVector a i).IsHomogeneous 1 := by
  have hX : ∀ (r : R) (l : Fin 3), (C r * X l : MvPolynomial (Fin 3) R).IsHomogeneous 1 :=
    fun r l => isHomogeneous_C_mul_X r l
  fin_cases i <;> exact (hX _ _).sub (hX _ _)

/-- `a × k` is transverse. -/
theorem crossVector_transverse (a : Fin 3 → R) : ∑ i, X i * crossVector a i = 0 := by
  simp [crossVector, Fin.sum_univ_three]
  ring

/-- **Transverse vector fields start at degree one:** `a × k` is not zero when `a ≠ 0`. -/
theorem crossVector_ne_zero {a : Fin 3 → R} (ha : a ≠ 0) : crossVector a ≠ 0 := by
  intro h
  refine ha ?_
  have h1 := congrArg (eval ![0, 0, 1]) (congrFun h 0)
  have h2 := congrArg (eval ![1, 0, 0]) (congrFun h 1)
  have h0 := congrArg (eval ![0, 1, 0]) (congrFun h 2)
  simp [crossVector] at h0 h1 h2
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

end Examples

/-! ## Size near zero momentum -/

/-- A real polynomial without terms of degree below `n` is bounded by `(Σ_m |c_m|) ‖k‖ⁿ` on the unit
ball. The norm is the largest `|k_i|`, which is at most the Euclidean norm. -/
theorem abs_eval_le_of_coeff_eq_zero {p : MvPolynomial (Fin 3) ℝ} {n : ℕ}
    (hp : ∀ m : Fin 3 →₀ ℕ, m.degree < n → p.coeff m = 0) {k : Fin 3 → ℝ} (hk : ‖k‖ ≤ 1) :
    |eval k p| ≤ (∑ m ∈ p.support, |p.coeff m|) * ‖k‖ ^ n := by
  rw [eval_eq', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hn : n ≤ m.degree := by
    by_contra hlt
    exact (mem_support_iff.1 hm) (hp m (not_le.1 hlt))
  calc |∏ i, k i ^ m i| = ∏ i, |k i| ^ m i := by simp only [Finset.abs_prod, abs_pow]
    _ ≤ ∏ i, ‖k‖ ^ m i := by
        gcongr with i
        exact norm_le_pi_norm k i
    _ = ‖k‖ ^ m.degree := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
    _ ≤ ‖k‖ ^ n := pow_le_pow_of_le_one (norm_nonneg _) hk hn

/-- **Cubic bound.** A symmetric transverse traceless real polynomial tensor, not necessarily
homogeneous, satisfies `|h_ij(k)| ≤ C ‖k‖³` for all entries on the unit ball. The norm is the
largest `|k_i|`, so the same bound holds with the Euclidean norm on the Euclidean unit ball. -/
theorem exists_abs_eval_le_cube {h : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)}
    (hs : h.IsSymm) (ht : ∀ j, ∑ i, X i * h i j = 0) (htr : h.trace = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : Fin 3 → ℝ, ‖k‖ ≤ 1 → ∀ i j, |eval k (h i j)| ≤ B * ‖k‖ ^ 3 := by
  refine ⟨∑ i, ∑ j, ∑ m ∈ (h i j).support, |(h i j).coeff m|, by positivity,
    fun k hk i j => ?_⟩
  refine (abs_eval_le_of_coeff_eq_zero
    (fun m hm => coeff_eq_zero_of_degree_lt_three two_ne_zero hs ht htr hm i j) hk).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (Finset.single_le_sum (f := fun j => ∑ m ∈ (h i j).support, |(h i j).coeff m|)
    (fun j _ => by positivity) (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum
    (f := fun i => ∑ j, ∑ m ∈ (h i j).support, |(h i j).coeff m|)
    (fun i _ => by positivity) (Finset.mem_univ i)

/-- On the second axis the `(1, 3)` entry of `ttCubic` has absolute value exactly `‖k‖³`. -/
theorem abs_eval_ttCubic_axis (s : ℝ) :
    |eval ![0, s, 0] (ttCubic ℝ 0 2)| = ‖![0, s, 0]‖ ^ 3 := by
  have hn : ‖![0, s, 0]‖ = |s| := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg s)).2 fun i => ?_) ?_
    · fin_cases i <;> simp
    · simpa using norm_le_pi_norm ![0, s, 0] 1
  have he : eval ![0, s, 0] (ttCubic ℝ 0 2) = -s ^ 3 := by
    simp [ttCubic, axialVector, polarVector]
    ring
  rw [hn, he, abs_neg, abs_pow]

/-- **The exponent `3` in `exists_abs_eval_le_cube` is optimal.** The entries of `ttCubic`, which is
symmetric, transverse and traceless, are not `O(‖k‖⁴)` on any ball around `k = 0`. -/
theorem not_exists_abs_eval_ttCubic_le_pow_four {r : ℝ} (hr : 0 < r) :
    ¬ ∃ B : ℝ, ∀ k : Fin 3 → ℝ, ‖k‖ ≤ r → ∀ i j, |eval k (ttCubic ℝ i j)| ≤ B * ‖k‖ ^ 4 := by
  rintro ⟨B, hB⟩
  have hn : ∀ s : ℝ, 0 < s → ‖![0, s, 0]‖ = s := fun s hs => by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hs.le).2 fun i => ?_) ?_
    · fin_cases i <;> simp [abs_of_pos hs, hs.le]
    · simpa [abs_of_pos hs] using norm_le_pi_norm ![0, s, 0] 1
  set s := min r (1 / (|B| + 1)) with hs
  have hs0 : 0 < s := lt_min hr (by positivity)
  have h := hB ![0, s, 0] ((hn s hs0).trans_le (min_le_left _ _)) 0 2
  rw [abs_eval_ttCubic_axis, hn s hs0] at h
  have h1 : 1 ≤ B * s := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hs0 3)
    linarith
  have h2 : s * (|B| + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  nlinarith [le_abs_self B]

/-- **Linear bound for vectors.** A transverse real polynomial vector field satisfies
`|v_i(k)| ≤ C ‖k‖` on the unit ball. -/
theorem exists_abs_eval_vector_le {v : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (hv : ∑ i, X i * v i = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : Fin 3 → ℝ, ‖k‖ ≤ 1 → ∀ i, |eval k (v i)| ≤ B * ‖k‖ := by
  refine ⟨∑ i, ∑ m ∈ (v i).support, |(v i).coeff m|, by positivity, fun k hk i => ?_⟩
  have hc : ∀ m : Fin 3 →₀ ℕ, m.degree < 1 → (v i).coeff m = 0 := fun m hm => by
    rw [(Finsupp.degree_eq_zero_iff m).1 (by omega)]
    exact coeff_zero_eq_zero_of_transverse_vector hv i
  have hb := abs_eval_le_of_coeff_eq_zero hc hk
  rw [pow_one] at hb
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact Finset.single_le_sum (f := fun i => ∑ m ∈ (v i).support, |(v i).coeff m|)
    (fun i _ => by positivity) (Finset.mem_univ i)

end SKEFTHawking.TransverseTracelessDegree
