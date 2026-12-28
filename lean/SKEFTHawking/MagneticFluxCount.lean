import SKEFTHawking.GaugeErasure
import Mathlib

/-!
# Conserved magnetic fluxes of a gauge theory

A long-wavelength mode of the gauge field needs a reason not to decay. For the photon the reason is
the conservation of magnetic flux: the two-form `F` is closed, whatever charged matter is present
(Grozdanov, Hofman, Iqbal, PRD 95, 096003). This file counts the fluxes of this kind for a general
gauge algebra `𝔤`.

1. **Which fluxes are conserved.** Let `ℓ` be a linear functional on `𝔤`. The two-form `ℓ(F)` is
   closed for every gauge field exactly when `ℓ` vanishes on all commutators
   (`fluxClosed_iff`). The equations of motion are not used, so matter does not change the result.
2. **How many there are.** The number is `dim 𝔤 - dim [𝔤, 𝔤]` (`finrank_flux_add_finrank_commutators`).
   For the algebra of a compact group it is the dimension of the centre (`finrank_flux_eq_center`).
3. **Examples.** `𝔲(N)` has one flux and `𝔰𝔲(N)` has none (`finrank_flux_u`, `finrank_flux_su`).
   The algebra of the Standard Model has one, from hypercharge (`finrank_flux_standardModel`).

So the test is whether the centre is continuous, and not whether the group is Abelian. `U(2)` is not
Abelian and has a conserved flux (`flux_of_nonabelian`).

## What this does not show

- The count is for functionals that are linear in `F` and closed for every gauge field. If a scalar
  field breaks the gauge group, the unbroken group can have more fluxes at low energy. They are
  conserved up to the effect of heavy monopoles. An example is `SU(2)` broken to `U(1)` by an
  adjoint field.
- A flux gives a massless photon only in the Coulomb phase. In a plasma it gives magnetic field lines
  that diffuse slowly.
- Without a conserved flux nothing protects a mode of the gauge field, and in general it decays. It
  can still live long if the coupling is weak. Fluids with a non-Abelian colour charge can be written
  down (Bistrovic, Jackiw, Li, Nair, Pi, PRD 67, 025013).

## References

- Gaiotto, Kapustin, Seiberg, Willett, JHEP 02 (2015) 172, arXiv:1412.5148.
- Grozdanov, Hofman, Iqbal, Phys. Rev. D 95, 096003 (2017), arXiv:1610.07392.
- Bistrovic, Jackiw, Li, Nair, Pi, Phys. Rev. D 67, 025013 (2003), arXiv:hep-th/0210143.
-/

noncomputable section

open Module Matrix

namespace SKEFTHawking.MagneticFluxCount

/-! ## 1. Functionals that vanish on commutators -/

section Algebra

variable (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- The linear functionals on the gauge algebra that vanish on all commutators. These are the elements of Mathlib's
`LieAlgebra.LieCharacter ℝ 𝔤`, here as a submodule of the dual space. -/
def fluxFunctionals : Submodule ℝ (Dual ℝ 𝔤) where
  carrier := {ℓ | ∀ x y : 𝔤, ℓ ⁅x, y⁆ = 0}
  add_mem' := fun {a b} ha hb x y => by
    rw [LinearMap.add_apply, ha x y, hb x y, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c a ha x y => by rw [LinearMap.smul_apply, ha x y, smul_zero]

variable {𝔤}

theorem mem_fluxFunctionals {ℓ : Dual ℝ 𝔤} :
    ℓ ∈ fluxFunctionals 𝔤 ↔ ∀ x y : 𝔤, ℓ ⁅x, y⁆ = 0 := Iff.rfl

variable (𝔤)

/-- The span of all commutators. -/
def commutators : Submodule ℝ 𝔤 := Submodule.span ℝ {z | ∃ x y : 𝔤, ⁅x, y⁆ = z}

theorem fluxFunctionals_eq_dualAnnihilator :
    fluxFunctionals 𝔤 = (commutators 𝔤).dualAnnihilator := by
  ext ℓ
  rw [mem_fluxFunctionals, Submodule.mem_dualAnnihilator]
  constructor
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem z hz => obtain ⟨x, y, rfl⟩ := hz; exact h x y
    | zero => exact map_zero ℓ
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, ha, smul_zero]
  · exact fun h x y => h _ (Submodule.subset_span ⟨x, y, rfl⟩)

/-- **The number of fluxes is `dim 𝔤 - dim [𝔤, 𝔤]`.** -/
theorem finrank_flux_add_finrank_commutators [FiniteDimensional ℝ 𝔤] :
    finrank ℝ (commutators 𝔤) + finrank ℝ (fluxFunctionals 𝔤) = finrank ℝ 𝔤 := by
  rw [fluxFunctionals_eq_dualAnnihilator]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

/-- **The number of fluxes is the dimension of the centre** if the algebra has a nondegenerate
    invariant form. The algebra of every compact group has one. -/
theorem finrank_flux_eq_center [FiniteDimensional ℝ 𝔤] (B : LinearMap.BilinForm ℝ 𝔤)
    (hB : B.Nondegenerate) (hinv : ∀ x y z : 𝔤, B ⁅x, y⁆ z = B x ⁅y, z⁆) :
    finrank ℝ (fluxFunctionals 𝔤) = finrank ℝ (LieAlgebra.center ℝ 𝔤).toSubmodule := by
  have h : (LieAlgebra.center ℝ 𝔤).toSubmodule.map (B.toDual hB).toLinearMap =
      fluxFunctionals 𝔤 := by
    ext ℓ
    obtain ⟨z, rfl⟩ := (B.toDual hB).surjective ℓ
    rw [mem_fluxFunctionals]
    constructor
    · rintro ⟨w, hw, hwz⟩ x y
      obtain rfl : w = z := (B.toDual hB).injective hwz
      have h0 : ⁅w, x⁆ = 0 := by
        rw [← lie_skew, neg_eq_zero]
        exact (LieModule.mem_maxTrivSubmodule ℝ 𝔤 𝔤 w).1 hw x
      rw [LinearMap.BilinForm.toDual_def, ← hinv, h0, map_zero, LinearMap.zero_apply]
    · intro hz
      refine ⟨z, (LieModule.mem_maxTrivSubmodule ℝ 𝔤 𝔤 z).2 fun x => ?_, rfl⟩
      rw [← lie_skew, neg_eq_zero]
      refine (B.toDual hB).injective (LinearMap.ext fun y => ?_)
      rw [LinearMap.BilinForm.toDual_def, hinv, map_zero, LinearMap.zero_apply]
      exact hz x y
  rw [← h]
  exact LinearEquiv.finrank_map_eq (B.toDual hB) _

/-- The fluxes of a product are those of the factors together. -/
def fluxProdEquiv (𝔥 : Type*) [LieRing 𝔥] [LieAlgebra ℝ 𝔥] :
    fluxFunctionals (𝔤 × 𝔥) ≃ₗ[ℝ] fluxFunctionals 𝔤 × fluxFunctionals 𝔥 where
  toFun ℓ := (⟨ℓ.1 ∘ₗ LinearMap.inl ℝ 𝔤 𝔥, fun x y => by
      simpa using ℓ.2 (x, 0) (y, 0)⟩, ⟨ℓ.1 ∘ₗ LinearMap.inr ℝ 𝔤 𝔥, fun x y => by
      simpa using ℓ.2 (0, x) (0, y)⟩)
  invFun p := ⟨p.1.1.coprod p.2.1, fun x y => by
      rw [LieAlgebra.Prod.bracket_apply, LinearMap.coprod_apply, p.1.2, p.2.2, add_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ℓ := by
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    simp
  right_inv p := by
    refine Prod.ext (Subtype.ext (LinearMap.ext fun x => ?_))
      (Subtype.ext (LinearMap.ext fun x => ?_)) <;> simp

theorem finrank_flux_prod (𝔥 : Type*) [LieRing 𝔥] [LieAlgebra ℝ 𝔥] [FiniteDimensional ℝ 𝔤]
    [FiniteDimensional ℝ 𝔥] :
    finrank ℝ (fluxFunctionals (𝔤 × 𝔥)) =
      finrank ℝ (fluxFunctionals 𝔤) + finrank ℝ (fluxFunctionals 𝔥) := by
  have h1 : Module.Free ℝ (fluxFunctionals 𝔤) := by
    let _ : AddCommGroup (fluxFunctionals 𝔤) := (fluxFunctionals 𝔤).addCommGroup
    exact Module.Free.of_divisionRing ℝ _
  have h2 : Module.Free ℝ (fluxFunctionals 𝔥) := by
    let _ : AddCommGroup (fluxFunctionals 𝔥) := (fluxFunctionals 𝔥).addCommGroup
    exact Module.Free.of_divisionRing ℝ _
  rw [(fluxProdEquiv 𝔤 𝔥).finrank_eq]
  exact Module.finrank_prod

end Algebra

/-! ## 2. Closed two-forms of the field strength -/

section Field

variable {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]

/-- The derivative of `f` in the direction `μ`. -/
def partialD (μ : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single μ 1)

theorem partialD_const (μ : Fin 4) (c : ℝ) (x : Fin 4 → ℝ) : partialD μ (fun _ => c) x = 0 := by
  simp [partialD]

theorem partialD_coord (μ ν : Fin 4) (c : ℝ) (x : Fin 4 → ℝ) :
    partialD μ (fun t => t ν * c) x = if μ = ν then c else 0 := by
  have h : HasFDerivAt (fun t : Fin 4 → ℝ => t ν * c)
      (c • (ContinuousLinearMap.proj ν : (Fin 4 → ℝ) →L[ℝ] ℝ)) x :=
    (ContinuousLinearMap.proj ν : (Fin 4 → ℝ) →L[ℝ] ℝ).hasFDerivAt.mul_const c
  rw [partialD, h.fderiv]
  by_cases e : μ = ν
  · subst e; simp
  · simp [e, Ne.symm e]

theorem differentiable_partialD {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (μ : Fin 4) :
    Differentiable ℝ (partialD μ f) :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).clm_apply
    (differentiable_const _)

/-- Partial derivatives commute. -/
theorem partialD_comm {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) : partialD μ (partialD ν f) x = partialD ν (partialD μ f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have h : ∀ α β : Fin 4, partialD α (partialD β f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single α 1) (Pi.single β 1) := by
    intro α β
    change fderiv ℝ (fun y => fderiv ℝ f y (Pi.single β 1)) x (Pi.single α 1) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

variable (b : Basis ι ℝ 𝔤)

/-- The value `A_μ(x)` of the gauge field with components `A μ a` in the basis `b`. -/
def fieldValue (A : Fin 4 → ι → (Fin 4 → ℝ) → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) : 𝔤 :=
  ∑ a, A μ a x • b a

/-- The field strength `F_μν = ∂_μ A_ν - ∂_ν A_μ + [A_μ, A_ν]`. -/
def fieldStrength (A : Fin 4 → ι → (Fin 4 → ℝ) → ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) : 𝔤 :=
  ∑ a, (partialD μ (A ν a) x - partialD ν (A μ a) x) • b a +
    ⁅fieldValue b A μ x, fieldValue b A ν x⁆

/-- The component `(dG)_μνρ` of the exterior derivative of a two-form. -/
def extDeriv (G : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ) (μ ν ρ : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  partialD μ (G ν ρ) x + partialD ν (G ρ μ) x + partialD ρ (G μ ν) x

/-- The two-form `ℓ(F)` is closed for every twice differentiable gauge field. -/
def FluxClosed (ℓ : Dual ℝ 𝔤) : Prop :=
  ∀ A : Fin 4 → ι → (Fin 4 → ℝ) → ℝ, (∀ μ a, ContDiff ℝ 2 (A μ a)) →
    ∀ μ ν ρ x, extDeriv (fun α β y => ℓ (fieldStrength b A α β y)) μ ν ρ x = 0

/-- A functional that vanishes on commutators gives a closed two-form. -/
theorem fluxClosed_of_mem {ℓ : Dual ℝ 𝔤} (hℓ : ℓ ∈ fluxFunctionals 𝔤) : FluxClosed b ℓ := by
  intro A hA μ ν ρ x
  have hF : ∀ α β, (fun y => ℓ (fieldStrength b A α β y)) =
      fun y => ∑ a, (partialD α (A β a) y - partialD β (A α a) y) * ℓ (b a) := by
    intro α β
    funext y
    rw [fieldStrength, map_add, hℓ, add_zero, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hP : ∀ γ α β, partialD γ (fun y => ℓ (fieldStrength b A α β y)) x =
      ∑ a, (partialD γ (partialD α (A β a)) x - partialD γ (partialD β (A α a)) x) *
        ℓ (b a) := by
    intro γ α β
    have hd : ∀ a, HasFDerivAt
        (fun y => (partialD α (A β a) y - partialD β (A α a) y) * ℓ (b a))
        (ℓ (b a) • (fderiv ℝ (partialD α (A β a)) x - fderiv ℝ (partialD β (A α a)) x)) x :=
      fun a => (((differentiable_partialD (hA β a) α) x).hasFDerivAt.sub
        ((differentiable_partialD (hA α a) β) x).hasFDerivAt).mul_const _
    rw [hF, partialD, (HasFDerivAt.fun_sum fun a _ => hd a).fderiv]
    simp [partialD, mul_comm]
  rw [extDeriv, hP, hP, hP, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [partialD_comm (hA ρ a) μ ν, partialD_comm (hA ν a) μ ρ, partialD_comm (hA μ a) ν ρ]
  ring

/-- **Which fluxes are conserved.** The two-form `ℓ(F)` is closed for every gauge field exactly when
    `ℓ` vanishes on commutators. -/
theorem fluxClosed_iff (ℓ : Dual ℝ 𝔤) : FluxClosed b ℓ ↔ ℓ ∈ fluxFunctionals 𝔤 := by
  refine ⟨fun h X Y => ?_, fluxClosed_of_mem b⟩
  -- the field `A₀ = X`, `A₁ = x₂ Y`, `A₂ = A₃ = 0`
  set A : Fin 4 → ι → (Fin 4 → ℝ) → ℝ :=
    ![fun a _ => b.repr X a, fun a t => t 2 * b.repr Y a, fun _ _ => 0, fun _ _ => 0] with hAdef
  have hA : ∀ μ a, ContDiff ℝ 2 (A μ a) := by
    intro μ a
    fin_cases μ
    · exact contDiff_const
    · change ContDiff ℝ 2 fun t : Fin 4 → ℝ => t 2 * b.repr Y a
      fun_prop
    · exact contDiff_const
    · exact contDiff_const
  have v0 : ∀ y, fieldValue b A 0 y = X := fun y => b.sum_repr X
  have v1 : ∀ y, fieldValue b A 1 y = y 2 • Y := by
    intro y
    calc fieldValue b A 1 y = ∑ a, y 2 • b.repr Y a • b a := by
          simp only [fieldValue, hAdef, Matrix.cons_val_one, Matrix.cons_val_zero, smul_smul]
      _ = y 2 • Y := by rw [← Finset.smul_sum, b.sum_repr]
  have v2 : ∀ y, fieldValue b A 2 y = 0 := fun y =>
    Finset.sum_eq_zero fun a _ => zero_smul ℝ (b a)
  have d0 : ∀ μ a y, partialD μ (A 0 a) y = 0 := fun μ a y => partialD_const μ _ y
  have d1 : ∀ μ a y, partialD μ (A 1 a) y = if μ = 2 then b.repr Y a else 0 :=
    fun μ a y => partialD_coord μ 2 _ y
  have d2 : ∀ μ a y, partialD μ (A 2 a) y = 0 := fun μ a y => partialD_const μ _ y
  have F01 : (fun y => ℓ (fieldStrength b A 0 1 y)) = fun y => y 2 * ℓ ⁅X, Y⁆ := by
    funext y
    simp [fieldStrength, v0, v1, d0, d1]
  have F12 : (fun y => ℓ (fieldStrength b A 1 2 y)) = fun _ => -ℓ Y := by
    funext y
    have : ∑ a, (partialD 1 (A 2 a) y - partialD 2 (A 1 a) y) • b a = -Y := by
      simp only [d1, d2, ite_true, zero_sub, neg_smul, Finset.sum_neg_distrib, b.sum_repr]
    rw [fieldStrength, this, v2, lie_zero, add_zero, map_neg]
  have F20 : (fun y => ℓ (fieldStrength b A 2 0 y)) = fun _ => 0 := by
    funext y
    simp [fieldStrength, v2, d0, d2]
  have key := h A hA 0 1 2 0
  rw [extDeriv, F01, F12, F20, partialD_const, partialD_const, partialD_coord, ite_eq_left rfl,
    zero_add, zero_add] at key
  exact key

end Field

/-! ## 3. Unitary groups and the Standard Model -/

section Unitary

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The algebra `𝔲(n)` of skew-Hermitian matrices. -/
def u : LieSubalgebra ℝ (Matrix n n ℂ) where
  carrier := {A | Aᴴ = -A}
  add_mem' := fun {a b} ha hb => by
    change (a + b)ᴴ = -(a + b)
    rw [conjTranspose_add, show aᴴ = -a from ha, show bᴴ = -b from hb, neg_add]
  zero_mem' := by simp
  smul_mem' := fun c a ha => by
    change (c • a)ᴴ = -(c • a)
    rw [conjTranspose_smul, show aᴴ = -a from ha, star_trivial, smul_neg]
  lie_mem' := fun {a b} ha hb => by
    change (a * b - b * a)ᴴ = -(a * b - b * a)
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, show aᴴ = -a from ha,
      show bᴴ = -b from hb]
    noncomm_ring

/-- The algebra `𝔰𝔲(n)` of skew-Hermitian matrices with zero trace. -/
def su : LieSubalgebra ℝ (Matrix n n ℂ) where
  carrier := {A | A ∈ u n ∧ A.trace = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨(u n).add_mem ha.1 hb.1, by rw [trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨(u n).zero_mem, trace_zero n ℂ⟩
  smul_mem' := fun c a ha => ⟨(u n).smul_mem c ha.1, by rw [trace_smul, ha.2, smul_zero]⟩
  lie_mem' := fun {a b} ha hb => ⟨(u n).lie_mem ha.1 hb.1, by
    change (a * b - b * a).trace = 0
    rw [trace_sub, trace_mul_comm, sub_self]⟩

variable {n}

instance (K : LieSubalgebra ℝ (Matrix n n ℂ)) : FiniteDimensional ℝ K :=
  inferInstanceAs (FiniteDimensional ℝ K.toSubmodule)

theorem mem_u {A : Matrix n n ℂ} : A ∈ u n ↔ Aᴴ = -A := Iff.rfl

theorem mem_su {A : Matrix n n ℂ} : A ∈ su n ↔ Aᴴ = -A ∧ A.trace = 0 := Iff.rfl

/-- The invariant form `-Re tr(XY)` on an algebra of matrices. -/
def traceForm (K : LieSubalgebra ℝ (Matrix n n ℂ)) : LinearMap.BilinForm ℝ K :=
  LinearMap.mk₂ ℝ (fun X Y => -((X : Matrix n n ℂ) * (Y : Matrix n n ℂ)).trace.re)
    (fun X X' Y => by simp [add_mul]; ring) (fun c X Y => by simp)
    (fun X Y Y' => by simp [mul_add]; ring) (fun c X Y => by simp)

theorem traceForm_apply (K : LieSubalgebra ℝ (Matrix n n ℂ)) (X Y : K) :
    traceForm K X Y = -((X : Matrix n n ℂ) * (Y : Matrix n n ℂ)).trace.re := rfl

theorem traceForm_invariant (K : LieSubalgebra ℝ (Matrix n n ℂ)) (X Y Z : K) :
    traceForm K ⁅X, Y⁆ Z = traceForm K X ⁅Y, Z⁆ := by
  have key : ∀ x y z : Matrix n n ℂ, ((x * y - y * x) * z).trace = (x * (y * z - z * y)).trace := by
    intro x y z
    rw [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc x y z,
      trace_mul_comm (y * x) z, ← Matrix.mul_assoc z y x, trace_mul_comm (z * y) x]
  exact congrArg (fun t : ℂ => -t.re) (key X Y Z)

open scoped ComplexOrder in
/-- The form is definite on skew-Hermitian matrices. -/
theorem traceForm_nondegenerate {K : LieSubalgebra ℝ (Matrix n n ℂ)} (hK : K ≤ u n) :
    (traceForm K).Nondegenerate := by
  have hdef : ∀ X : K, traceForm K X X = 0 → X = 0 := by
    intro X hX
    have hs : (X : Matrix n n ℂ)ᴴ = -(X : Matrix n n ℂ) := hK X.2
    have hp : ((X : Matrix n n ℂ) * (X : Matrix n n ℂ)ᴴ).trace = 0 := by
      have hre : ((X : Matrix n n ℂ) * (X : Matrix n n ℂ)ᴴ).trace.re = 0 := by
        rw [hs, mul_neg, trace_neg, Complex.neg_re]
        exact hX
      have him : ((X : Matrix n n ℂ) * (X : Matrix n n ℂ)ᴴ).trace.im = 0 := by
        have h := trace_conjTranspose ((X : Matrix n n ℂ) * (X : Matrix n n ℂ)ᴴ)
        rw [conjTranspose_mul, conjTranspose_conjTranspose] at h
        exact Complex.conj_eq_iff_im.1 h.symm
      exact Complex.ext hre him
    exact Subtype.ext (trace_mul_conjTranspose_self_eq_zero_iff.1 hp)
  exact ⟨fun X h => hdef X (h X), fun X h => hdef X (h X)⟩

/-- For a compact algebra of matrices the number of fluxes is the dimension of the centre. -/
theorem finrank_flux_of_le_u {K : LieSubalgebra ℝ (Matrix n n ℂ)} (hK : K ≤ u n) :
    finrank ℝ (fluxFunctionals K) = finrank ℝ (LieAlgebra.center ℝ K).toSubmodule :=
  finrank_flux_eq_center K (traceForm K) (traceForm_nondegenerate hK) (traceForm_invariant K)

/-- A matrix that commutes with all traceless skew-Hermitian matrices is scalar. -/
theorem scalar_of_commute_su {Z : Matrix n n ℂ} (h : ∀ X ∈ su n, X * Z = Z * X) :
    ∃ c : ℂ, Z = c • (1 : Matrix n n ℂ) := by
  have hall : ∀ M : Matrix n n ℂ, M.trace = 0 → M * Z = Z * M := by
    intro M hM
    set S := M - Mᴴ with hS
    set T := Complex.I • (M + Mᴴ) with hT
    have tr : Mᴴ.trace = 0 := by rw [trace_conjTranspose, hM, star_zero]
    have hS' : S ∈ su n := ⟨by
      rw [mem_u, hS, conjTranspose_sub, conjTranspose_conjTranspose, neg_sub], by
      rw [hS, trace_sub, hM, tr, sub_zero]⟩
    have hT' : T ∈ su n := ⟨by
      rw [mem_u, hT, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
        Complex.star_def, Complex.conj_I, neg_smul, add_comm], by
      rw [hT, trace_smul, trace_add, hM, tr, add_zero, smul_zero]⟩
    have e : M = (1 / 2 : ℂ) • S - (Complex.I / 2) • T := by
      rw [hS, hT, smul_smul, show Complex.I / 2 * Complex.I = -(1 / 2) by
        rw [div_mul_eq_mul_div, Complex.I_mul_I]; ring, neg_smul, sub_neg_eq_add, ← smul_add,
        show M - Mᴴ + (M + Mᴴ) = (2 : ℂ) • M by rw [two_smul]; abel, smul_smul]
      norm_num
    rw [e, sub_mul, mul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      h S hS', h T hT']
  obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_single (M := Z) fun i j hij =>
    hall (Matrix.single i j 1) (by simp [Matrix.trace_single_eq_of_ne, hij])
  exact ⟨c, by rw [← hc, scalar_apply, ← smul_one_eq_diagonal]⟩

theorem su_le_u : su n ≤ u n := fun _ h => h.1

/-- **`SU(N)` has no conserved flux of this kind.** -/
theorem finrank_flux_su : finrank ℝ (fluxFunctionals (su n)) = 0 := by
  rw [finrank_flux_of_le_u su_le_u]
  have h : (LieAlgebra.center ℝ (su n)).toSubmodule = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro Z hZ
    have hc : ∀ X ∈ su n, X * (Z : Matrix n n ℂ) = Z * X := fun X hX => by
      have h0 := congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule _ _ _ Z).1 hZ ⟨X, hX⟩)
      exact sub_eq_zero.1 h0
    obtain ⟨c, hcZ⟩ := scalar_of_commute_su hc
    refine Subtype.ext ?_
    rcases isEmpty_or_nonempty n with hn | hn
    · exact Subsingleton.elim _ _
    · have ht := Z.2.2
      rw [hcZ, trace_smul, trace_one, smul_eq_mul, mul_eq_zero] at ht
      rw [hcZ, ht.resolve_right (Nat.cast_ne_zero.2 Fintype.card_ne_zero), zero_smul]
      rfl
  rw [h, finrank_bot]

/-- **`U(N)` has one conserved flux.** It belongs to the trace of `F`. -/
theorem finrank_flux_u [Nonempty n] : finrank ℝ (fluxFunctionals (u n)) = 1 := by
  rw [finrank_flux_of_le_u le_rfl]
  have hI : Complex.I • (1 : Matrix n n ℂ) ∈ u n := by
    rw [mem_u, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_I, neg_smul]
  have hmem : (⟨_, hI⟩ : u n) ∈ (LieAlgebra.center ℝ (u n)).toSubmodule :=
    (LieModule.mem_maxTrivSubmodule _ _ _ _).2 fun X => Subtype.ext (by
      change (X : Matrix n n ℂ) * (Complex.I • 1) - (Complex.I • 1) * X = 0
      rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self])
  refine finrank_eq_one (⟨⟨_, hI⟩, hmem⟩ : (LieAlgebra.center ℝ (u n)).toSubmodule) ?_ ?_
  · intro h0
    have h1 := congrFun (congrFun (congrArg (fun z => ((z.1 : u n) : Matrix n n ℂ)) h0)
      (Classical.arbitrary n)) (Classical.arbitrary n)
    simp at h1
  · rintro ⟨Z, hZ⟩
    have hc : ∀ X ∈ su n, X * (Z : Matrix n n ℂ) = Z * X := fun X hX => by
      have h0 := congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule _ _ _ Z).1 hZ ⟨X, su_le_u hX⟩)
      exact sub_eq_zero.1 h0
    obtain ⟨c, hcZ⟩ := scalar_of_commute_su hc
    have hre : c.re = 0 := by
      have h1 := congrFun (congrFun (show (Z : Matrix n n ℂ)ᴴ = -(Z : Matrix n n ℂ) from Z.2)
        (Classical.arbitrary n)) (Classical.arbitrary n)
      rw [hcZ] at h1
      have h2 := congrArg Complex.re h1
      simp at h2
      linarith
    refine ⟨c.im, Subtype.ext (Subtype.ext ?_)⟩
    change c.im • Complex.I • (1 : Matrix n n ℂ) = (Z : Matrix n n ℂ)
    rw [hcZ, ← smul_assoc]
    congr 1
    apply Complex.ext <;> simp [hre]

end Unitary

/-- **The Standard Model has one conserved flux.** It is the magnetic flux of hypercharge. After the
    breaking of the electroweak symmetry the photon carries it. -/
theorem finrank_flux_standardModel :
    finrank ℝ (fluxFunctionals (su (Fin 3) × su (Fin 2) × u (Fin 1))) = 1 := by
  rw [finrank_flux_prod, finrank_flux_prod, finrank_flux_su, finrank_flux_su, finrank_flux_u]

/-- **A non-Abelian group can keep a flux.** `U(2)` is not Abelian, so it fails the test
    `GaugeErasure.SurvivesHydro`, and it has one conserved flux. -/
theorem flux_of_nonabelian :
    ¬ GaugeErasure.SurvivesHydro (Matrix.unitaryGroup (Fin 2) ℂ) ∧
      finrank ℝ (fluxFunctionals (u (Fin 2))) = 1 := by
  refine ⟨GaugeErasure.not_survivesHydro_of_noncomm _ ⟨⟨!![0, 1; 1, 0], ?_⟩,
    ⟨!![1, 0; 0, -1], ?_⟩, fun h => ?_⟩, finrank_flux_u⟩
  · rw [mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, star_apply]
  · rw [mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, star_apply]
  · have h1 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
    simp at h1
    norm_num [Complex.ext_iff] at h1

end SKEFTHawking.MagneticFluxCount
