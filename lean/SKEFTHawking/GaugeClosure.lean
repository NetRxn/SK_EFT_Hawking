/-
Copyright (c) 2026 SK-EFT-Hawking project. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
-/
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.LinearCombination

/-!
# A non-abelian gauge transformation closes only for a derivation

Let `𝔤` be a Lie algebra over a field `K`, `F` a commutative `K`-algebra of functions and `D` a
linear operator on `F`. The `𝔤`-valued functions are `F ⊗[K] 𝔤`, with the bracket
`⁅f ⊗ x, g ⊗ y⁆ = f g ⊗ ⁅x, y⁆`, and `D` acts on the first factor. Consider

  `δ_α A = D α + ⁅A, α⁆`.

The commutator of two such transformations is (`gaugeCommutator_eq`)

  `(δ_α δ_β - δ_β δ_α) A = δ_⁅α, β⁆ A + (⁅D α, β⁆ + ⁅α, D β⁆ - D ⁅α, β⁆)`.

## Main statements

* `closes_iff_derivation`: if some double bracket `⁅⁅x, y⁆, w⁆` of `𝔤` is not zero, the commutator
  is again a transformation, with a parameter that does not depend on `A`, if and only if `D` is a
  derivation. `closes_iff_derivation_of_center_eq_bot` is the case of a nonzero `𝔤` with trivial
  centre.
* `parameter_eq_lie`: for trivial centre the parameter is `⁅α, β⁆`.
* `closes_of_abelian` and `closes_of_surjective`: a hypothesis on `𝔤` is needed. If `𝔤` is abelian,
  every `D` closes. If all double brackets vanish, every surjective `D` closes, whether or not it
  is a derivation.
* `pderiv_closes`, `secondOrder_not_closes`: on polynomials, `∂ᵢ` closes for every `𝔤`, and
  `∂ᵢ ∂ⱼ` does not if some double bracket is nonzero, for instance for `sl(2)`.
  `secondOrder_linear_failure` gives the failure on linear functions.
* `secondOrder_closes_iff`: on polynomials in characteristic zero, a single operator `∂ᵢ ∂ⱼ` closes
  if and only if all double brackets of `𝔤` vanish. The Heisenberg algebra is not abelian
  (`heisenberg_class_two`) and closes for each single `∂ᵢ ∂ⱼ` (`secondOrder_closes_heisenberg`), so
  "not abelian" alone is not a sufficient hypothesis for one operator.
* `vector_closes`: for `δ A_i = ∂ᵢ α + ⁅A_i, α⁆` one parameter serves all components, for every `𝔤`.
* `symmetricTensor_closes_iff`: for the tensor field `δ A_ij = ∂ᵢ ∂ⱼ α + ⁅A_ij, α⁆` with at least
  two variables, one parameter must serve all components, and this is possible if and only if `𝔤` is
  abelian (for `2 ≠ 0` in `K`). The Heisenberg algebra does not close here.
* `symmetricTensor_not_closes`: for any positive number of variables, including one, the tensor
  field does not close if some double bracket of `𝔤` is nonzero.

## Scope

The theorem covers only this transformation, with parameters that do not depend on `A` and no other
fields. Theories with further fields, field-dependent parameters or another transformation law are
outside it. Whether a given published theory is of this form is not examined here. The mobility of
charges is a separate matter and is not touched. The classical fact that the derivations of the
smooth functions on `ℝᵈ` are the first-order operators `vⁱ ∂ᵢ` is not used or proved here.
-/

namespace SKEFTHawking.GaugeClosure

open TensorProduct

variable {K F 𝔤 : Type*} [Field K] [CommRing F] [Algebra K F] [LieRing 𝔤] [LieAlgebra K 𝔤]

/-! ## Transformations and their commutator -/

/-- The gauge transformation `δ_α A = D α + ⁅A, α⁆` of a `𝔤`-valued function `A`. -/
noncomputable def gaugeVar (D : F →ₗ[K] F) (α A : F ⊗[K] 𝔤) : F ⊗[K] 𝔤 :=
  D.rTensor 𝔤 α + ⁅A, α⁆

/-- The commutator `(δ_α δ_β - δ_β δ_α) A`. Here `δ_α δ_β A` is the change of `δ_β A` when `A`
changes by `δ_α A`; since `δ_β` is affine in `A`, the finite difference is the derivative. -/
noncomputable def gaugeCommutator (D : F →ₗ[K] F) (α β A : F ⊗[K] 𝔤) : F ⊗[K] 𝔤 :=
  (gaugeVar D β (A + gaugeVar D α A) - gaugeVar D β A) -
    (gaugeVar D α (A + gaugeVar D β A) - gaugeVar D α A)

/-- The failure of the Leibniz rule for the bracket, `⁅D α, β⁆ + ⁅α, D β⁆ - D ⁅α, β⁆`. -/
noncomputable def leibnizDefect (D : F →ₗ[K] F) (α β : F ⊗[K] 𝔤) : F ⊗[K] 𝔤 :=
  ⁅D.rTensor 𝔤 α, β⁆ + ⁅α, D.rTensor 𝔤 β⁆ - D.rTensor 𝔤 ⁅α, β⁆

/-- The transformations with operator `D` close: the commutator of any two is a transformation
whose parameter does not depend on the field `A`. -/
def Closes (D : F →ₗ[K] F) (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra K 𝔤] : Prop :=
  ∀ α β : F ⊗[K] 𝔤, ∃ γ : F ⊗[K] 𝔤, ∀ A, gaugeCommutator D α β A = gaugeVar D γ A

/-- The commutator is the transformation with parameter `⁅α, β⁆` plus the Leibniz defect. This
uses the Jacobi identity and holds for every linear `D`. -/
theorem gaugeCommutator_eq (D : F →ₗ[K] F) (α β A : F ⊗[K] 𝔤) :
    gaugeCommutator D α β A = gaugeVar D ⁅α, β⁆ A + leibnizDefect D α β := by
  have h1 : ⁅⁅A, α⁆, β⁆ - ⁅⁅A, β⁆, α⁆ = ⁅A, ⁅α, β⁆⁆ := by
    rw [leibniz_lie A α β, ← lie_skew α ⁅A, β⁆]
    abel
  have h2 : ⁅D.rTensor 𝔤 β, α⁆ = -⁅α, D.rTensor 𝔤 β⁆ := (lie_skew _ _).symm
  simp only [gaugeCommutator, gaugeVar, leibnizDefect, add_lie, h2, ← h1]
  abel

/-- The Leibniz defect on products: `(Df g + f Dg - D(fg)) ⊗ ⁅x, y⁆`. -/
theorem leibnizDefect_tmul (D : F →ₗ[K] F) (f g : F) (x y : 𝔤) :
    leibnizDefect D (f ⊗ₜ[K] x) (g ⊗ₜ[K] y) = (D f * g + f * D g - D (f * g)) ⊗ₜ[K] ⁅x, y⁆ := by
  simp [leibnizDefect, LieAlgebra.ExtendScalars.bracket_tmul, add_tmul, sub_tmul]

/-- The Leibniz defect is additive in the first parameter. -/
theorem leibnizDefect_add_left (D : F →ₗ[K] F) (α α' β : F ⊗[K] 𝔤) :
    leibnizDefect D (α + α') β = leibnizDefect D α β + leibnizDefect D α' β := by
  simp only [leibnizDefect, map_add, add_lie]
  abel

/-- The Leibniz defect is additive in the second parameter. -/
theorem leibnizDefect_add_right (D : F →ₗ[K] F) (α β β' : F ⊗[K] 𝔤) :
    leibnizDefect D α (β + β') = leibnizDefect D α β + leibnizDefect D α β' := by
  simp only [leibnizDefect, map_add, lie_add]
  abel

/-- If `D` obeys the Leibniz rule on `F`, it does so for the bracket of `F ⊗ 𝔤`. -/
theorem leibnizDefect_eq_zero {D : F →ₗ[K] F} (hD : ∀ f g, D (f * g) = D f * g + f * D g)
    (α β : F ⊗[K] 𝔤) : leibnizDefect D α β = 0 := by
  induction α with
  | add α α' h h' => rw [leibnizDefect_add_left, h, h', add_zero]
  | tmul f x =>
    induction β with
    | add β β' h h' => rw [leibnizDefect_add_right, h, h', add_zero]
    | tmul g y => rw [leibnizDefect_tmul, hD, sub_self, zero_tmul]

/-! ## The theorem -/

/-- **A derivation closes, with parameter `⁅α, β⁆`.** There is no condition on `𝔤`. -/
theorem gaugeCommutator_of_leibniz {D : F →ₗ[K] F}
    (hD : ∀ f g, D (f * g) = D f * g + f * D g) (α β A : F ⊗[K] 𝔤) :
    gaugeCommutator D α β A = gaugeVar D ⁅α, β⁆ A := by
  rw [gaugeCommutator_eq, leibnizDefect_eq_zero hD, add_zero]

/-- `D` acts on the functions and a constant `1 ⊗ w` on `𝔤`, so the two commute. -/
theorem rTensor_lie_one_tmul (D : F →ₗ[K] F) (t : F ⊗[K] 𝔤) (w : 𝔤) :
    D.rTensor 𝔤 ⁅t, (1 : F) ⊗ₜ[K] w⁆ = ⁅D.rTensor 𝔤 t, (1 : F) ⊗ₜ[K] w⁆ := by
  induction t with
  | add a b ha hb => rw [add_lie, map_add, ha, hb, map_add, add_lie]
  | tmul f x => simp [LieAlgebra.ExtendScalars.bracket_tmul]

/-- Over a field, `f ⊗ u = 0` with `u ≠ 0` gives `f = 0`. -/
theorem eq_zero_of_tmul_eq_zero {f : F} {u : 𝔤} (hu : u ≠ 0) (h : f ⊗ₜ[K] u = 0) : f = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace K F
  refine (map_eq_zero_iff b.repr b.repr.injective).mp (Finsupp.ext fun i => ?_)
  have h1 := DFunLike.congr_fun (congrArg (TensorProduct.equivFinsuppOfBasisLeft b) h) i
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_zero] at h1
  exact (smul_eq_zero.mp h1).resolve_right hu

/-- **Closure forces the Leibniz rule.** If some double bracket `⁅⁅x, y⁆, w⁆` is not zero and the
transformations close, then `D (f g) = (D f) g + f (D g)`. -/
theorem leibniz_of_closes {D : F →ₗ[K] F} {x y w : 𝔤} (hne : ⁅⁅x, y⁆, w⁆ ≠ 0)
    (h : Closes D 𝔤) (f g : F) : D (f * g) = D f * g + f * D g := by
  obtain ⟨γ, hγ⟩ := h (f ⊗ₜ x) (g ⊗ₜ y)
  set c : F ⊗[K] 𝔤 := ⁅f ⊗ₜ[K] x, g ⊗ₜ[K] y⁆ with hc
  set W : F ⊗[K] 𝔤 := (1 : F) ⊗ₜ[K] w with hW
  have h0 := hγ 0
  have h1 := hγ W
  rw [gaugeCommutator_eq, ← hc] at h0 h1
  simp only [gaugeVar, zero_lie, add_zero] at h0 h1
  have h2 : ⁅W, c⁆ = ⁅W, γ⁆ := by
    rw [← h0] at h1
    have h3 : D.rTensor 𝔤 c + leibnizDefect D (f ⊗ₜ x) (g ⊗ₜ y) + ⁅W, c⁆
        = D.rTensor 𝔤 c + leibnizDefect D (f ⊗ₜ x) (g ⊗ₜ y) + ⁅W, γ⁆ := by
      rw [← h1]; abel
    exact add_left_cancel h3
  have h4 : ⁅c, W⁆ = ⁅γ, W⁆ := by rw [← lie_skew, h2, lie_skew]
  have h5 : ⁅leibnizDefect D (f ⊗ₜ[K] x) (g ⊗ₜ[K] y), W⁆ = 0 := by
    have h6 := congrArg (fun t => ⁅t, W⁆) h0
    simp only [add_lie] at h6
    rw [← rTensor_lie_one_tmul, ← rTensor_lie_one_tmul, ← hW, h4] at h6
    exact add_eq_left.mp h6
  rw [leibnizDefect_tmul, hW, LieAlgebra.ExtendScalars.bracket_tmul, mul_one] at h5
  exact (sub_eq_zero.mp (eq_zero_of_tmul_eq_zero hne h5)).symm

/-- **Closure is equivalent to the Leibniz rule.** Let some double bracket of `𝔤` be nonzero. Then
the transformations `δ_α A = D α + ⁅A, α⁆` close, with parameters that do not depend on `A`, if and
only if `D` is a derivation of `F`. `𝔤 = sl(2)` satisfies the hypothesis (`sl2_double_bracket`).
Without the hypothesis the statement fails: `closes_of_surjective`. -/
theorem closes_iff_derivation (D : F →ₗ[K] F) (h𝔤 : ∃ x y w : 𝔤, ⁅⁅x, y⁆, w⁆ ≠ 0) :
    Closes D 𝔤 ↔ ∃ d : Derivation K F F, (d : F →ₗ[K] F) = D := by
  constructor
  · intro h
    obtain ⟨x, y, w, hne⟩ := h𝔤
    have hL := leibniz_of_closes hne h
    exact ⟨Derivation.mk' D fun a b => by rw [hL, smul_eq_mul, smul_eq_mul]; ring, rfl⟩
  · rintro ⟨d, rfl⟩ α β
    refine ⟨⁅α, β⁆, gaugeCommutator_of_leibniz (fun f g => ?_) α β⟩
    simp only [Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
    ring

/-- A nonzero Lie algebra with trivial centre has a nonzero double bracket. -/
theorem exists_double_bracket [Nontrivial 𝔤] (hZ : LieAlgebra.center K 𝔤 = ⊥) :
    ∃ x y w : 𝔤, ⁅⁅x, y⁆, w⁆ ≠ 0 := by
  have key : ∀ z : 𝔤, (∀ w : 𝔤, ⁅w, z⁆ = 0) → z = 0 := fun z hz => by
    have : z ∈ LieAlgebra.center K 𝔤 := hz
    rwa [hZ, LieSubmodule.mem_bot] at this
  by_contra! h
  obtain ⟨z, hz⟩ := exists_ne (0 : 𝔤)
  refine hz (key z fun w => key _ fun v => ?_)
  rw [← lie_skew, h, neg_zero]

/-- **The case of trivial centre.** For a nonzero `𝔤` with trivial centre, in particular for a
semisimple one, the transformations close if and only if `D` is a derivation. -/
theorem closes_iff_derivation_of_center_eq_bot [Nontrivial 𝔤] (D : F →ₗ[K] F)
    (hZ : LieAlgebra.center K 𝔤 = ⊥) :
    Closes D 𝔤 ↔ ∃ d : Derivation K F F, (d : F →ₗ[K] F) = D :=
  closes_iff_derivation D (exists_double_bracket hZ)

/-- **The parameter of the commutator.** If `𝔤` has trivial centre and the commutator of `δ_α` and
`δ_β` is `δ_γ` for all fields, then `γ = ⁅α, β⁆`. -/
theorem parameter_eq_lie {D : F →ₗ[K] F} (hZ : LieAlgebra.center K 𝔤 = ⊥) {α β γ : F ⊗[K] 𝔤}
    (h : ∀ A, gaugeCommutator D α β A = gaugeVar D γ A) : γ = ⁅α, β⁆ := by
  have h1 : ∀ A : F ⊗[K] 𝔤, ⁅A, γ - ⁅α, β⁆⁆ = 0 := by
    intro A
    have h0 := h 0
    have hA := h A
    rw [gaugeCommutator_eq] at h0 hA
    simp only [gaugeVar, zero_lie, add_zero] at h0 hA
    rw [← h0] at hA
    rw [lie_sub, sub_eq_zero]
    have h3 : D.rTensor 𝔤 ⁅α, β⁆ + leibnizDefect D α β + ⁅A, γ⁆
        = D.rTensor 𝔤 ⁅α, β⁆ + leibnizDefect D α β + ⁅A, ⁅α, β⁆⁆ := by
      rw [← hA]; abel
    exact add_left_cancel h3
  rw [← sub_eq_zero]
  obtain ⟨t, ht⟩ : ∃ t, t = γ - ⁅α, β⁆ := ⟨_, rfl⟩
  rw [← ht] at h1 ⊢
  let b := Module.Basis.ofVectorSpace K F
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b t
  have hc : ∀ i, c i = 0 := by
    intro i
    have hz : c i ∈ LieAlgebra.center K 𝔤 := by
      refine (LieModule.mem_maxTrivSubmodule K 𝔤 𝔤 (c i)).mpr fun w => ?_
      have h2 := h1 ((1 : F) ⊗ₜ w)
      have h3 : (c.mapRange (fun u => ⁅w, u⁆) (lie_zero w)).sum (fun i m => b i ⊗ₜ[K] m) = 0 := by
        rw [Finsupp.sum_mapRange_index (by simp), ← h2, Finsupp.sum, Finsupp.sum, lie_sum]
        simp [LieAlgebra.ExtendScalars.bracket_tmul]
      have h4 := TensorProduct.sum_tmul_basis_left_eq_zero b _ h3
      simpa using DFunLike.congr_fun h4 i
    rwa [hZ, LieSubmodule.mem_bot] at hz
  rw [Finsupp.sum]
  exact Finset.sum_eq_zero fun i _ => by rw [hc, tmul_zero]

/-! ## The hypothesis on the algebra is needed -/

/-- For an abelian `𝔤` the commutator is the transformation with parameter zero, for every linear
`D` and every `α`, `β`. -/
theorem gaugeCommutator_of_abelian (D : F →ₗ[K] F) (h𝔤 : ∀ x y : 𝔤, ⁅x, y⁆ = 0)
    (α β A : F ⊗[K] 𝔤) : gaugeCommutator D α β A = gaugeVar D 0 A := by
  have h0 : ∀ s t : F ⊗[K] 𝔤, ⁅s, t⁆ = 0 := by
    intro s t
    induction s with
    | add a b ha hb => rw [add_lie, ha, hb, add_zero]
    | tmul f x =>
      induction t with
      | add a b ha hb => rw [lie_add, ha, hb, add_zero]
      | tmul g y => rw [LieAlgebra.ExtendScalars.bracket_tmul, h𝔤, tmul_zero]
  simp [gaugeCommutator, gaugeVar, h0]

/-- **Abelian counterexample.** For an abelian `𝔤` the transformations close for every linear `D`;
the commutator vanishes. -/
theorem closes_of_abelian (D : F →ₗ[K] F) (h𝔤 : ∀ x y : 𝔤, ⁅x, y⁆ = 0) : Closes D 𝔤 :=
  fun α β => ⟨0, gaugeCommutator_of_abelian D h𝔤 α β⟩

/-- **Algebras without double brackets.** If all double brackets of `𝔤` vanish, every surjective `D`
closes: the Leibniz defect is absorbed by a central term in the parameter. On polynomials in
characteristic zero this covers `D = ∂ᵢ ∂ⱼ` (`secondOrder_closes_iff`), so being non-abelian is not
enough in `closes_iff_derivation`. -/
theorem closes_of_surjective {D : F →ₗ[K] F} (hD : Function.Surjective D)
    (h𝔤 : ∀ x y w : 𝔤, ⁅⁅x, y⁆, w⁆ = 0) : Closes D 𝔤 := by
  have key : ∀ α β : F ⊗[K] 𝔤, ∃ z : F ⊗[K] 𝔤,
      D.rTensor 𝔤 z = leibnizDefect D α β ∧ ∀ A : F ⊗[K] 𝔤, ⁅A, z⁆ = 0 := by
    intro α β
    induction α with
    | add a b ha hb =>
      obtain ⟨z, hz, hz'⟩ := ha
      obtain ⟨u, hu, hu'⟩ := hb
      exact ⟨z + u, by rw [map_add, hz, hu, leibnizDefect_add_left],
        fun A => by rw [lie_add, hz', hu', add_zero]⟩
    | tmul f x =>
      induction β with
      | add a b ha hb =>
        obtain ⟨z, hz, hz'⟩ := ha
        obtain ⟨u, hu, hu'⟩ := hb
        exact ⟨z + u, by rw [map_add, hz, hu, leibnizDefect_add_right],
          fun A => by rw [lie_add, hz', hu', add_zero]⟩
      | tmul g y =>
        obtain ⟨p, hp⟩ := hD (D f * g + f * D g - D (f * g))
        refine ⟨p ⊗ₜ ⁅x, y⁆, by rw [LinearMap.rTensor_tmul, hp, leibnizDefect_tmul], fun A => ?_⟩
        induction A with
        | add a b ha hb => rw [add_lie, ha, hb, add_zero]
        | tmul q w =>
          rw [LieAlgebra.ExtendScalars.bracket_tmul, ← lie_skew, h𝔤, neg_zero, tmul_zero]
  intro α β
  obtain ⟨z, hz, hz'⟩ := key α β
  refine ⟨⁅α, β⁆ + z, fun A => ?_⟩
  rw [gaugeCommutator_eq, ← hz]
  simp only [gaugeVar, map_add, lie_add, hz']
  abel

/-! ## First and second order operators on polynomials -/

/-- **Failure for a product of two derivations.** For `D = d₁ d₂` the commutator misses the
transformation with parameter `⁅α, β⁆` by `⁅d₁ α, d₂ β⁆ + ⁅d₂ α, d₁ β⁆`. -/
theorem gaugeCommutator_comp (d₁ d₂ : Derivation K F F) (α β A : F ⊗[K] 𝔤) :
    gaugeCommutator ((d₁ : F →ₗ[K] F) ∘ₗ (d₂ : F →ₗ[K] F)) α β A =
      gaugeVar ((d₁ : F →ₗ[K] F) ∘ₗ (d₂ : F →ₗ[K] F)) ⁅α, β⁆ A
        - (⁅(d₁ : F →ₗ[K] F).rTensor 𝔤 α, (d₂ : F →ₗ[K] F).rTensor 𝔤 β⁆
          + ⁅(d₂ : F →ₗ[K] F).rTensor 𝔤 α, (d₁ : F →ₗ[K] F).rTensor 𝔤 β⁆) := by
  rw [gaugeCommutator_eq, sub_eq_add_neg]
  congr 1
  induction α with
  | add a b ha hb =>
    rw [leibnizDefect_add_left, ha, hb]
    simp only [map_add, add_lie]
    abel
  | tmul f x =>
    induction β with
    | add a b ha hb =>
      rw [leibnizDefect_add_right, ha, hb]
      simp only [map_add, lie_add]
      abel
    | tmul g y =>
      simp only [leibnizDefect_tmul, LinearMap.rTensor_tmul,
        LieAlgebra.ExtendScalars.bracket_tmul, ← add_tmul, ← neg_tmul]
      congr 1
      simp only [LinearMap.comp_apply, Derivation.coeFn_coe, Derivation.leibniz, map_add,
        smul_eq_mul]
      ring

/-- **One parameter for two operators.** Let `d` and `e` be commuting derivations, `e f = 0` and
`⁅x, y⁆ ≠ 0`. If one `γ` gives the commutator of `f ⊗ x` and `g ⊗ y` at `A = 0` for `d e` and for
`e e`, then `e (d f · e g) = 0`. -/
theorem tensor_obstruction {d e : Derivation K F F} (hc : ∀ p, d (e p) = e (d p)) {f g : F}
    (hf : e f = 0) {x y : 𝔤} (hxy : ⁅x, y⁆ ≠ 0) {γ : F ⊗[K] 𝔤}
    (h1 : gaugeCommutator ((d : F →ₗ[K] F) ∘ₗ (e : F →ₗ[K] F)) (f ⊗ₜ x) (g ⊗ₜ y) 0 =
      gaugeVar ((d : F →ₗ[K] F) ∘ₗ (e : F →ₗ[K] F)) γ 0)
    (h2 : gaugeCommutator ((e : F →ₗ[K] F) ∘ₗ (e : F →ₗ[K] F)) (f ⊗ₜ x) (g ⊗ₜ y) 0 =
      gaugeVar ((e : F →ₗ[K] F) ∘ₗ (e : F →ₗ[K] F)) γ 0) : e (d f * e g) = 0 := by
  have he : (e : F →ₗ[K] F).rTensor 𝔤 (f ⊗ₜ[K] x) = 0 := by
    rw [LinearMap.rTensor_tmul, Derivation.coeFn_coe, hf, zero_tmul]
  rw [gaugeCommutator_comp, he] at h1 h2
  simp only [gaugeVar, zero_lie, add_zero, sub_zero, LinearMap.rTensor_comp_apply,
    LinearMap.rTensor_tmul, LieAlgebra.ExtendScalars.bracket_tmul, Derivation.coeFn_coe] at h1 h2
  have hcomm : ∀ t : F ⊗[K] 𝔤, (e : F →ₗ[K] F).rTensor 𝔤 ((d : F →ₗ[K] F).rTensor 𝔤 t) =
      (d : F →ₗ[K] F).rTensor 𝔤 ((e : F →ₗ[K] F).rTensor 𝔤 t) := by
    intro t
    rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply]
    congr 2
    exact LinearMap.ext fun p => (hc p).symm
  have h3 := congrArg ((e : F →ₗ[K] F).rTensor 𝔤) h1
  rw [hcomm, ← h2] at h3
  simp only [map_sub, LinearMap.rTensor_tmul, LinearMap.comp_apply, Derivation.coeFn_coe,
    hc] at h3
  exact eq_zero_of_tmul_eq_zero hxy (sub_eq_self.mp h3)

section Polynomials

open MvPolynomial

variable {σ : Type*}

/-- The second order operator `∂ᵢ ∂ⱼ` on polynomials. -/
noncomputable def secondOrder (K : Type*) [Field K] {σ : Type*} (i j : σ) :
    MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
  (pderiv i : Derivation K _ _).toLinearMap ∘ₗ (pderiv j : Derivation K _ _).toLinearMap

/-- **First order closes.** With `D = ∂ᵢ` on polynomials the transformations close for every Lie
algebra. -/
theorem pderiv_closes (i : σ) :
    Closes ((pderiv i : Derivation K (MvPolynomial σ K) _) :
      MvPolynomial σ K →ₗ[K] MvPolynomial σ K) 𝔤 := fun α β =>
  ⟨⁅α, β⁆, gaugeCommutator_of_leibniz (fun f g => by
    simp only [Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]; ring) α β⟩

/-- **The vector field closes.** For `δ A_i = ∂ᵢ α + ⁅A_i, α⁆` the commutator has the parameter
`⁅α, β⁆` for all components at once, for every Lie algebra. -/
theorem vector_closes (α β : MvPolynomial σ K ⊗[K] 𝔤) :
    ∃ γ : MvPolynomial σ K ⊗[K] 𝔤, ∀ (A : σ → MvPolynomial σ K ⊗[K] 𝔤) (i : σ),
      gaugeCommutator (pderiv i : Derivation K (MvPolynomial σ K) _).toLinearMap α β (A i) =
        gaugeVar (pderiv i : Derivation K (MvPolynomial σ K) _).toLinearMap γ (A i) :=
  ⟨⁅α, β⁆, fun A i => gaugeCommutator_of_leibniz (fun f g => by
    simp only [Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]; ring) α β (A i)⟩

/-- **Failure on linear functions.** For `α = xᵢ ⊗ x` and `β = xⱼ ⊗ y` the commutator misses the
transformation with parameter `⁅α, β⁆` by the constant `⁅x, y⁆`, or by `2 ⁅x, y⁆` if `i = j`. -/
theorem secondOrder_linear_failure [DecidableEq σ] (i j : σ) (x y : 𝔤)
    (A : MvPolynomial σ K ⊗[K] 𝔤) :
    gaugeCommutator (secondOrder K i j) (X i ⊗ₜ x) (X j ⊗ₜ y) A =
      gaugeVar (secondOrder K i j)
          ⁅(X i : MvPolynomial σ K) ⊗ₜ[K] x, (X j : MvPolynomial σ K) ⊗ₜ[K] y⁆ A
        - (if i = j then 2 else 1 : MvPolynomial σ K) ⊗ₜ[K] ⁅x, y⁆ := by
  rw [secondOrder, gaugeCommutator_comp]
  congr 1
  simp only [LinearMap.rTensor_tmul, LieAlgebra.ExtendScalars.bracket_tmul, ← add_tmul,
    Derivation.coeFn_coe]
  congr 1
  by_cases h : i = j
  · subst h
    simp [one_add_one_eq_two]
  · simp [h, pderiv_X_of_ne (Ne.symm h), pderiv_X_of_ne h]

/-- **Second order does not close.** In characteristic zero, if some double bracket of `𝔤` is not
zero, the transformations with `D = ∂ᵢ ∂ⱼ` on polynomials do not close. -/
theorem secondOrder_not_closes [CharZero K] (h𝔤 : ∃ x y w : 𝔤, ⁅⁅x, y⁆, w⁆ ≠ 0) (i j : σ) :
    ¬ Closes (secondOrder K i j) 𝔤 := by
  classical
  intro h
  obtain ⟨x, y, w, hne⟩ := h𝔤
  have h1 := leibniz_of_closes hne h (X i) (X j)
  by_cases hij : i = j
  · subst hij
    have h2 := congrArg (eval (0 : σ → K)) h1
    simp only [secondOrder, one_add_one_eq_two, LinearMap.comp_apply, Derivation.coeFn_coe,
      Derivation.leibniz, pderiv_X_self, smul_eq_mul, mul_one, map_add, pderiv_one, mul_zero,
      zero_mul, add_zero, map_ofNat, map_zero] at h2
    exact two_ne_zero h2
  · simp [secondOrder, pderiv_X_of_ne hij] at h1

/-- In characteristic zero, `∂ᵢ` maps the polynomials onto the polynomials. -/
theorem pderiv_surjective [CharZero K] (i : σ) :
    Function.Surjective (pderiv i : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) := by
  classical
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    refine ⟨monomial (u + Finsupp.single i 1) (a / ((u i : K) + 1)), ?_⟩
    have h0 : (u i : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (u i)
    rw [pderiv_monomial, add_tsub_cancel_right]
    congr 1
    simp [h0]
  | add p q hp hq =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    exact ⟨p' + q', map_add _ _ _⟩

/-- **Which algebras close at second order.** In characteristic zero, the transformations with
`D = ∂ᵢ ∂ⱼ` on polynomials close if and only if all double brackets of `𝔤` vanish. Abelian
algebras satisfy this, and so does the Heisenberg algebra (`heisenberg_class_two`), which is not
abelian. No algebra with trivial centre does, except zero (`exists_double_bracket`). -/
theorem secondOrder_closes_iff [CharZero K] (i j : σ) :
    Closes (secondOrder K i j) 𝔤 ↔ ∀ x y w : 𝔤, ⁅⁅x, y⁆, w⁆ = 0 := by
  constructor
  · intro h
    by_contra! h'
    exact secondOrder_not_closes h' i j h
  · exact closes_of_surjective ((pderiv_surjective i).comp (pderiv_surjective j))

section Heisenberg

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Heisenberg algebra: strictly upper triangular `3 × 3` matrices with the commutator. -/
def heisenberg (K : Type*) [Field K] : LieSubalgebra K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {M | ∀ i j, j ≤ i → M i j = 0}
  add_mem' ha hb i j h := by simp [ha i j h, hb i j h]
  zero_mem' i j _ := rfl
  smul_mem' c a ha i j h := by simp [ha i j h]
  lie_mem' {a b} ha hb i j h := by
    have key : ∀ a b : Matrix (Fin 3) (Fin 3) K, (∀ i j, j ≤ i → a i j = 0) →
        (∀ i j, j ≤ i → b i j = 0) → (a * b) i j = 0 := by
      intro a b ha hb
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases le_total k i with h1 | h1
      · rw [ha i k h1, zero_mul]
      · rw [hb k j (h.trans h1), mul_zero]
    rw [Ring.lie_def, Matrix.sub_apply, key a b ha hb, key b a hb ha, sub_zero]

/-- The Heisenberg algebra is not abelian, and all its double brackets vanish. By
`secondOrder_closes_iff`, being non-abelian does not obstruct closure for a single operator
`∂ᵢ ∂ⱼ`. It does for the tensor field with all components (`symmetricTensor_closes_iff`). -/
theorem heisenberg_class_two (K : Type*) [Field K] :
    (∃ x y : heisenberg K, ⁅x, y⁆ ≠ 0) ∧ ∀ x y w : heisenberg K, ⁅⁅x, y⁆, w⁆ = 0 := by
  constructor
  · refine ⟨⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], ?_⟩, ⟨!![0, 0, 0; 0, 0, 1; 0, 0, 0], ?_⟩, fun h => ?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    · have h1 := congrArg (fun m : heisenberg K => m.1 0 2) h
      simp [Ring.lie_def] at h1
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨w, hw⟩
    ext i j
    have hx' : ∀ i j, j ≤ i → x i j = 0 := hx
    have hy' : ∀ i j, j ≤ i → y i j = 0 := hy
    have hw' : ∀ i j, j ≤ i → w i j = 0 := hw
    fin_cases i <;> fin_cases j <;>
      simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_three, hx', hy', hw']

/-- In characteristic zero, each single operator `∂ᵢ ∂ⱼ` closes for the Heisenberg algebra, which
is not abelian. The parameter depends on the operator; see `symmetricTensor_closes_iff`. -/
theorem secondOrder_closes_heisenberg [CharZero K] (i j : σ) :
    Closes (secondOrder K i j) (heisenberg K) :=
  (secondOrder_closes_iff i j).mpr (heisenberg_class_two K).2

end Heisenberg

/-- In `sl(2)`, `⁅⁅e, f⁆, e⁆ = 2 e`, which is not zero in characteristic zero. -/
theorem sl2_double_bracket [CharZero K] :
    ∃ x y w : LieAlgebra.SpecialLinear.sl (Fin 2) K, ⁅⁅x, y⁆, w⁆ ≠ 0 := by
  refine ⟨⟨!![0, 1; 0, 0], ?_⟩, ⟨!![0, 0; 1, 0], ?_⟩, ⟨!![0, 1; 0, 0], ?_⟩, fun h => ?_⟩
  · simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]
  · simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]
  · simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]
  · have h1 := congrArg (fun m : LieAlgebra.SpecialLinear.sl (Fin 2) K => m.1 0 1) h
    simp [Ring.lie_def, one_add_one_eq_two] at h1

/-- `sl(2)` has trivial centre in characteristic zero, so it is also an instance of
`closes_iff_derivation_of_center_eq_bot` and `parameter_eq_lie`. -/
theorem sl2_center_eq_bot [CharZero K] :
    LieAlgebra.center K (LieAlgebra.SpecialLinear.sl (Fin 2) K) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  have htr : z.1 0 0 + z.1 1 1 = 0 := by
    have h1 := z.2
    simpa [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two] using h1
  have he := hz ⟨!![0, 1; 0, 0], by simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩
  have hf := hz ⟨!![0, 0; 1, 0], by simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩
  have he0 := congrArg (fun m : LieAlgebra.SpecialLinear.sl (Fin 2) K => m.1 0 0) he
  have he1 := congrArg (fun m : LieAlgebra.SpecialLinear.sl (Fin 2) K => m.1 0 1) he
  have hf0 := congrArg (fun m : LieAlgebra.SpecialLinear.sl (Fin 2) K => m.1 0 0) hf
  simp only [Fin.isValue, LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.cons_mul,
    Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.symm_of, Matrix.empty_mul, Matrix.coe_rowEquiv,
    Matrix.row_of, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val', Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, zero_mul, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, zero_add, add_zero, Matrix.mul_apply, mul_zero, sub_zero,
    ZeroMemClass.coe_zero, Matrix.zero_apply, mul_one, zero_sub, neg_eq_zero] at he0 he1 hf0
  have h11 : z.1 1 1 = 0 := by
    have h2 : (2 : K) * z.1 1 1 = 0 := by linear_combination he1 + htr
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have h00 : z.1 0 0 = 0 := by linear_combination htr - h11
  rw [LieSubmodule.mem_bot]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h11, he0, hf0]

/-- For `sl(2)` and polynomials, `∂ᵢ ∂ⱼ` does not close. -/
theorem secondOrder_not_closes_sl2 [CharZero K] (i j : σ) :
    ¬ Closes (secondOrder K i j) (LieAlgebra.SpecialLinear.sl (Fin 2) K) :=
  secondOrder_not_closes sl2_double_bracket i j

/-- **The symmetric tensor field.** Let `δ_α A_ij = ∂ᵢ ∂ⱼ α + ⁅A_ij, α⁆` act on fields with
`A_ij = A_ji`. In characteristic zero, if some double bracket of `𝔤` is not zero, there are `α` and
`β` such that no parameter `γ`, independent of the field, gives the commutator for all symmetric
fields and all components. One variable is enough here. With two or more variables the hypothesis
weakens to "not abelian": `symmetricTensor_closes_iff`. -/
theorem symmetricTensor_not_closes [CharZero K] [Nonempty σ]
    (h𝔤 : ∃ x y w : 𝔤, ⁅⁅x, y⁆, w⁆ ≠ 0) :
    ¬ ∀ α β : MvPolynomial σ K ⊗[K] 𝔤, ∃ γ : MvPolynomial σ K ⊗[K] 𝔤,
      ∀ A : σ → σ → MvPolynomial σ K ⊗[K] 𝔤, (∀ i j, A i j = A j i) → ∀ i j,
        gaugeCommutator (secondOrder K i j) α β (A i j) =
          gaugeVar (secondOrder K i j) γ (A i j) := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty σ›
  refine secondOrder_not_closes (K := K) h𝔤 i i fun α β => ?_
  obtain ⟨γ, hγ⟩ := h α β
  exact ⟨γ, fun A => hγ (fun _ _ => A) (fun _ _ => rfl) i i⟩

/-- Partial derivatives of polynomials commute. -/
private lemma pderiv_comm_apply (i j : σ) (p : MvPolynomial σ K) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  have h : ⁅(pderiv i : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)), pderiv j⁆ = 0 :=
    MvPolynomial.derivation_ext fun k => by
      refine (Derivation.commutator_apply ..).trans ?_
      simp [pderiv_X, Pi.single_apply, apply_ite]
  exact sub_eq_zero.mp ((Derivation.commutator_apply ..).symm.trans (DFunLike.congr_fun h p))

/-- **The tensor field closes only for an abelian algebra.** Let there be two different variables
and let `2 ≠ 0` in `K`. For `δ_α A_ij = ∂ᵢ ∂ⱼ α + ⁅A_ij, α⁆` on symmetric fields, with one parameter
`γ` for all components, the commutator is always a transformation if and only if `𝔤` is abelian.

For `⁅x, y⁆ ≠ 0` take `α = xᵢ ⊗ x` and `β = xⱼ² ⊗ y`. At `A = 0` the difference `u = γ - ⁅α, β⁆`
obeys `∂ᵢ ∂ⱼ u = -2 xⱼ ⊗ ⁅x, y⁆` and `∂ⱼ ∂ⱼ u = 0`, and the two values of
`∂ⱼ ∂ᵢ ∂ⱼ u` disagree. -/
theorem symmetricTensor_closes_iff (h2 : (2 : K) ≠ 0) {i j : σ} (hij : i ≠ j) :
    (∀ α β : MvPolynomial σ K ⊗[K] 𝔤, ∃ γ : MvPolynomial σ K ⊗[K] 𝔤,
      ∀ A : σ → σ → MvPolynomial σ K ⊗[K] 𝔤, (∀ a b, A a b = A b a) → ∀ a b,
        gaugeCommutator (secondOrder K a b) α β (A a b) =
          gaugeVar (secondOrder K a b) γ (A a b)) ↔ ∀ x y : 𝔤, ⁅x, y⁆ = 0 := by
  classical
  constructor
  · intro h
    by_contra! h'
    obtain ⟨x, y, hxy⟩ := h'
    obtain ⟨γ, hγ⟩ := h (X i ⊗ₜ x) ((X j ^ 2) ⊗ₜ y)
    have h3 := tensor_obstruction (d := pderiv i) (e := pderiv j) (pderiv_comm_apply i j)
      (pderiv_X_of_ne hij) hxy (hγ (fun _ _ => 0) (fun _ _ => rfl) i j)
      (hγ (fun _ _ => 0) (fun _ _ => rfl) j j)
    have h5 : pderiv j (2 : MvPolynomial σ K) = 0 := by
      rw [← one_add_one_eq_two, map_add, pderiv_one, add_zero]
    have h4 : (2 : MvPolynomial σ K) = 0 := by
      simpa [pderiv_X_self, Derivation.leibniz, sq, ← two_mul, one_add_one_eq_two, h5] using h3
    refine h2 (C_injective σ K ?_)
    rw [map_ofNat, h4, C_0]
  · exact fun h α β => ⟨0, fun A _ a b => gaugeCommutator_of_abelian _ h α β (A a b)⟩

end Polynomials

end SKEFTHawking.GaugeClosure
