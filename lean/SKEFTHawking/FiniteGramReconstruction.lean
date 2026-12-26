import SKEFTHawking.FinitePositiveKernel

/-! Reconstruction for Gram kernels. When a positive kernel is the Gram matrix of a
finite family in an inner product space, its null-quotient space is isometric to the
span of that family: null coefficients are those with zero synthesis, the dimension is
the rank of the family, families with nested spans give isometric inclusions, and an
operator preserving the span acts on the reconstructed space with the symmetry and
positivity of its sesquilinear kernel. The kernel is matched to its Gram matrix by an
equation used only inside proofs, so no reconstructed space is transported. -/

noncomputable section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace SKEFTHawking.FiniteGramReconstruction
open FinitePositiveKernel

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

section Realization
variable {K : Matrix ι ι ℂ} {v : ι → E} (hK : K.PosSemidef) (h : K = gram ℂ v)

/-- Synthesis sends coefficients to the vector they name. -/
def synth (hK : K.PosSemidef) (v : ι → E) : Coefficients hK →ₗ[ℂ] E :=
  Fintype.linearCombination ℂ v

theorem synth_apply (c : Coefficients hK) : synth hK v c = ∑ i, (c : ι → ℂ) i • v i :=
  Fintype.linearCombination_apply ℂ v c

theorem synth_single [DecidableEq ι] (i : ι) :
    synth hK v (Pi.single i 1 : Coefficients hK) = v i := by
  refine (synth_apply hK _).trans ?_
  simp [Pi.single_apply, ite_smul]

theorem range_synth : LinearMap.range (synth hK v) = Submodule.span ℂ (Set.range v) :=
  Fintype.range_linearCombination ℂ v

include h in
/-- The kernel pairing of a Gram matrix is the ambient inner product of syntheses. -/
theorem pairing_gram (x y : Coefficients hK) :
    pairing K x y = ⟪synth hK v x, synth hK v y⟫_ℂ := by
  subst h
  rw [synth_apply, synth_apply]
  exact star_dotProduct_gram_mulVec v x y

include h in
/-- Null coefficients are exactly those with zero synthesis. -/
theorem mk_eq_zero_iff_synth (c : Coefficients hK) : mk K hK c = 0 ↔ synth hK v c = 0 := by
  rw [mk_eq_zero_iff, pairing_gram hK h, inner_self_eq_zero]

include h in
/-- Two coefficient vectors name the same class exactly when they synthesize equally. -/
theorem mk_eq_mk_iff_synth (c d : Coefficients hK) :
    mk K hK c = mk K hK d ↔ synth hK v c = synth hK v d := by
  rw [mk_eq_mk_iff, pairing_gram hK h, inner_self_eq_zero, map_sub, sub_eq_zero]

private def realizeLinear : Space K hK →ₗ[ℂ] E :=
  ((nullSpace K hK).liftQ (synth hK v) (fun c hc =>
    LinearMap.mem_ker.mpr ((mk_eq_zero_iff_synth hK h c).mp hc))).comp
  (quotientEquiv K hK).symm.toLinearMap

private theorem realizeLinear_mk (c : Coefficients hK) :
    realizeLinear hK h (mk K hK c) = synth hK v c := by
  have e : (quotientEquiv K hK).symm (mk K hK c) = Submodule.Quotient.mk c := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  rw [realizeLinear, LinearMap.comp_apply, LinearEquiv.coe_coe, e]
  exact Submodule.liftQ_apply _ _ _

/-- The reconstructed space of a Gram kernel embeds isometrically in the ambient space. -/
def realize : Space K hK →ₗᵢ[ℂ] E :=
  (realizeLinear hK h).isometryOfInner (by
    intro z w
    obtain ⟨x, rfl⟩ := mk_surjective _ _ z
    obtain ⟨y, rfl⟩ := mk_surjective _ _ w
    rw [realizeLinear_mk, realizeLinear_mk, inner_mk, pairing_gram hK h])

@[simp] theorem realize_mk (c : Coefficients hK) :
    realize hK h (mk K hK c) = synth hK v c :=
  realizeLinear_mk hK h c

/-- Each kernel vector is sent to the member of the family it stands for. -/
@[simp] theorem realize_feature [DecidableEq ι] (i : ι) :
    realize hK h (feature K hK i) = v i :=
  (realize_mk hK h _).trans (synth_single hK i)

/-- The image is the span of the generating family. -/
theorem range_realize :
    LinearMap.range (realize hK h).toLinearMap = Submodule.span ℂ (Set.range v) := by
  rw [← range_synth hK]
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    obtain ⟨c, rfl⟩ := mk_surjective _ _ z
    exact ⟨c, (realize_mk hK h c).symm⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨mk _ _ c, realize_mk hK h c⟩

theorem realize_mem_span (z : Space K hK) :
    realize hK h z ∈ Submodule.span ℂ (Set.range v) := by
  rw [← range_realize hK h]
  exact ⟨z, rfl⟩

include h in
/-- The reconstructed dimension is the rank of the generating family. -/
theorem finrank_space :
    Module.finrank ℂ (Space K hK) = Module.finrank ℂ (Submodule.span ℂ (Set.range v)) := by
  rw [← range_realize hK h, LinearMap.finrank_range_of_inj (realize hK h).injective]

/-- The reconstructed space is the span of the family, isometrically. -/
def spanEquiv : Space K hK ≃ₗᵢ[ℂ] Submodule.span ℂ (Set.range v) :=
  LinearIsometryEquiv.ofSurjective
    ({ (realize hK h).toLinearMap.codRestrict (Submodule.span ℂ (Set.range v))
          (realize_mem_span hK h) with
        norm_map' := fun z => (realize hK h).norm_map z } :
      Space K hK →ₗᵢ[ℂ] Submodule.span ℂ (Set.range v)) (by
      rintro ⟨x, hx⟩
      have hx' := hx
      rw [← range_realize hK h] at hx'
      obtain ⟨z, hz⟩ := hx'
      exact ⟨z, Subtype.ext hz⟩)

@[simp] theorem coe_spanEquiv (z : Space K hK) :
    (spanEquiv hK h z : E) = realize hK h z := rfl

@[simp] theorem realize_spanEquiv_symm (x : Submodule.span ℂ (Set.range v)) :
    realize hK h ((spanEquiv hK h).symm x) = x := by
  rw [← coe_spanEquiv, LinearIsometryEquiv.apply_symm_apply]

/-- A spanning family reconstructs the whole ambient space. -/
def topEquiv (ht : Submodule.span ℂ (Set.range v) = ⊤) : Space K hK ≃ₗᵢ[ℂ] E :=
  LinearIsometryEquiv.ofSurjective (realize hK h) (by
    intro x
    have hx : x ∈ LinearMap.range (realize hK h).toLinearMap := by
      rw [range_realize hK h, ht]; exact Submodule.mem_top
    exact hx)

@[simp] theorem topEquiv_apply (ht : Submodule.span ℂ (Set.range v) = ⊤) (z : Space K hK) :
    topEquiv hK h ht z = realize hK h z := rfl

include h in
theorem finrank_space_of_span_eq_top
    (ht : Submodule.span ℂ (Set.range v) = ⊤) :
    Module.finrank ℂ (Space K hK) = Module.finrank ℂ E := by
  rw [finrank_space hK h, ht, finrank_top]

end Realization

section Inclusion
variable {K : Matrix ι ι ℂ} {v : ι → E} (hK : K.PosSemidef) (h : K = gram ℂ v)
variable {L : Matrix κ κ ℂ} {w : κ → E} (hL : L.PosSemidef) (g : L = gram ℂ w)

/-- Families with nested spans give an isometric inclusion of reconstructed spaces. -/
def inclusion (hs : Submodule.span ℂ (Set.range v) ≤ Submodule.span ℂ (Set.range w)) :
    Space K hK →ₗᵢ[ℂ] Space L hL :=
  (spanEquiv hL g).symm.toLinearIsometry.comp
    ((Submodule.inclusion hs).isometryOfInner (fun _ _ => rfl) |>.comp
      (spanEquiv hK h).toLinearIsometry)

/-- The inclusion is the unique map compatible with the two realizations. -/
@[simp] theorem realize_inclusion
    (hs : Submodule.span ℂ (Set.range v) ≤ Submodule.span ℂ (Set.range w)) (z : Space K hK) :
    realize hL g (inclusion hK h hL g hs z) = realize hK h z := by
  change realize hL g ((spanEquiv hL g).symm (Submodule.inclusion hs (spanEquiv hK h z))) = _
  rw [realize_spanEquiv_symm]
  rfl

/-- On representatives the inclusion is any change of coefficients preserving synthesis. -/
theorem inclusion_mk
    (hs : Submodule.span ℂ (Set.range v) ≤ Submodule.span ℂ (Set.range w))
    (c : Coefficients hK) (d : Coefficients hL) (hcd : synth hL w d = synth hK v c) :
    inclusion hK h hL g hs (mk K hK c) = mk L hL d := by
  apply (realize hL g).injective
  rw [realize_inclusion, realize_mk, realize_mk, hcd]

/-- Kernel vectors go to kernel vectors when the family members agree. -/
theorem inclusion_feature [DecidableEq ι] [DecidableEq κ]
    (hs : Submodule.span ℂ (Set.range v) ≤ Submodule.span ℂ (Set.range w)) (i : ι) (j : κ)
    (hij : w j = v i) :
    inclusion hK h hL g hs (feature K hK i) = feature L hL j := by
  apply (realize hL g).injective
  rw [realize_inclusion, realize_feature, realize_feature, hij]

theorem inclusion_refl (z : Space K hK) : inclusion hK h hK h le_rfl z = z := by
  apply (realize hK h).injective
  rw [realize_inclusion]

theorem inclusion_trans {μ : Type*} [Fintype μ] {N : Matrix μ μ ℂ} {u : μ → E}
    (hN : N.PosSemidef) (f : N = gram ℂ u)
    (h₁ : Submodule.span ℂ (Set.range v) ≤ Submodule.span ℂ (Set.range w))
    (h₂ : Submodule.span ℂ (Set.range w) ≤ Submodule.span ℂ (Set.range u))
    (z : Space K hK) :
    inclusion hL g hN f h₂ (inclusion hK h hL g h₁ z) =
      inclusion hK h hN f (h₁.trans h₂) z := by
  apply (realize hN f).injective
  rw [realize_inclusion, realize_inclusion, realize_inclusion]

/-- Families with the same span reconstruct the same space. -/
def spanCongr (hs : Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range w)) :
    Space K hK ≃ₗᵢ[ℂ] Space L hL :=
  LinearIsometryEquiv.ofSurjective (inclusion hK h hL g hs.le) (by
    intro z
    refine ⟨inclusion hL g hK h hs.ge z, ?_⟩
    rw [inclusion_trans, inclusion_refl])

@[simp] theorem realize_spanCongr
    (hs : Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range w)) (z : Space K hK) :
    realize hL g (spanCongr hK h hL g hs z) = realize hK h z :=
  realize_inclusion hK h hL g hs.le z

end Inclusion

section Operator

section Preserves
variable {F : Type*} [AddCommGroup F] [Module ℂ F]

/-- The operator maps the span of the family into itself. -/
def Preserves (v : ι → F) (T : F →ₗ[ℂ] F) : Prop :=
  ∀ x ∈ Submodule.span ℂ (Set.range v), T x ∈ Submodule.span ℂ (Set.range v)

omit [Fintype ι] in
/-- Span preservation is checked on the generating family. -/
theorem preserves_iff_generators (v : ι → F) (T : F →ₗ[ℂ] F) :
    Preserves v T ↔ ∀ i, T (v i) ∈ Submodule.span ℂ (Set.range v) := by
  constructor
  · exact fun hT i => hT _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro hT x hx
    have hle : Submodule.span ℂ (Set.range v) ≤ (Submodule.span ℂ (Set.range v)).comap T :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hT i)
    exact hle hx

omit [Fintype ι] in
theorem preserves_id (v : ι → F) : Preserves v LinearMap.id := fun _ hx => hx

omit [Fintype ι] in
theorem Preserves.comp {v : ι → F} {T U : F →ₗ[ℂ] F} (hT : Preserves v T)
    (hU : Preserves v U) : Preserves v (T.comp U) := fun x hx => hT _ (hU x hx)

omit [Fintype ι] in
theorem Preserves.add {v : ι → F} {T U : F →ₗ[ℂ] F} (hT : Preserves v T)
    (hU : Preserves v U) : Preserves v (T + U) :=
  fun x hx => Submodule.add_mem _ (hT x hx) (hU x hx)

omit [Fintype ι] in
theorem Preserves.smul {v : ι → F} {T : F →ₗ[ℂ] F} (hT : Preserves v T) (c : ℂ) :
    Preserves v (c • T) :=
  fun x hx => Submodule.smul_mem _ c (hT x hx)

end Preserves

/-- The sesquilinear kernel of an operator in the generating family. -/
def twisted (v : ι → E) (T : E →ₗ[ℂ] E) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ⟪v i, T (v j)⟫_ℂ

omit [Fintype ι] in
theorem twisted_id (v : ι → E) : twisted v LinearMap.id = gram ℂ v := rfl

omit [Fintype ι] in
/-- Hermitian symmetry of the twisted kernel is symmetry of the operator on the family. -/
theorem twisted_isHermitian_iff_generators (v : ι → E) (T : E →ₗ[ℂ] E) :
    (twisted v T).IsHermitian ↔ ∀ i j, ⟪T (v i), v j⟫_ℂ = ⟪v i, T (v j)⟫_ℂ := by
  constructor
  · intro hh i j
    have e := congrFun (congrFun hh.eq i) j
    simp only [twisted, conjTranspose_apply, of_apply, RCLike.star_def, inner_conj_symm] at e
    exact e
  · intro hs
    ext i j
    simp only [twisted, conjTranspose_apply, of_apply, RCLike.star_def, inner_conj_symm]
    exact hs i j

variable {K : Matrix ι ι ℂ} {v : ι → E} (hK : K.PosSemidef) (h : K = gram ℂ v)
variable {T : E →ₗ[ℂ] E}

/-- An operator preserving the span acts on the reconstructed space. -/
def restrict (hT : Preserves v T) : Space K hK →ₗ[ℂ] Space K hK :=
  (spanEquiv hK h).symm.toLinearEquiv.toLinearMap.comp
    ((T.restrict hT).comp (spanEquiv hK h).toLinearEquiv.toLinearMap)

@[simp] theorem realize_restrict (hT : Preserves v T) (z : Space K hK) :
    realize hK h (restrict hK h hT z) = T (realize hK h z) := by
  change realize hK h ((spanEquiv hK h).symm (T.restrict hT (spanEquiv hK h z))) = _
  rw [realize_spanEquiv_symm]
  rfl

theorem restrict_mk (hT : Preserves v T) (c d : Coefficients hK)
    (hcd : synth hK v d = T (synth hK v c)) :
    restrict hK h hT (mk K hK c) = mk K hK d := by
  apply (realize hK h).injective
  rw [realize_restrict, realize_mk, realize_mk, hcd]

theorem restrict_id : restrict hK h (preserves_id v) = LinearMap.id := by
  refine LinearMap.ext fun z => (realize hK h).injective ?_
  rw [realize_restrict]
  rfl

theorem restrict_add {U : E →ₗ[ℂ] E} (hT : Preserves v T) (hU : Preserves v U) :
    restrict hK h (hT.add hU) = restrict hK h hT + restrict hK h hU := by
  refine LinearMap.ext fun z => (realize hK h).injective ?_
  rw [realize_restrict, LinearMap.add_apply, LinearMap.add_apply, map_add, realize_restrict,
    realize_restrict]

theorem restrict_smul (hT : Preserves v T) (c : ℂ) :
    restrict hK h (hT.smul c) = c • restrict hK h hT := by
  refine LinearMap.ext fun z => (realize hK h).injective ?_
  rw [realize_restrict, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, realize_restrict]

theorem restrict_comp {U : E →ₗ[ℂ] E} (hT : Preserves v T) (hU : Preserves v U) :
    restrict hK h (hT.comp hU) = (restrict hK h hT).comp (restrict hK h hU) := by
  refine LinearMap.ext fun z => (realize hK h).injective ?_
  rw [realize_restrict]
  change _ = realize hK h (restrict hK h hT (restrict hK h hU z))
  rw [realize_restrict, realize_restrict]
  rfl

theorem inner_restrict (hT : Preserves v T) (z w : Space K hK) :
    ⟪z, restrict hK h hT w⟫_ℂ = ⟪realize hK h z, T (realize hK h w)⟫_ℂ := by
  rw [← realize_restrict, LinearIsometry.inner_map_map]

theorem norm_restrict (hT : Preserves v T) (z : Space K hK) :
    ‖restrict hK h hT z‖ = ‖T (realize hK h z)‖ := by
  rw [← realize_restrict, LinearIsometry.norm_map]

/-- Contraction on the span descends to contraction on the reconstructed space. -/
theorem norm_restrict_le (hT : Preserves v T)
    (hc : ∀ x ∈ Submodule.span ℂ (Set.range v), ‖T x‖ ≤ ‖x‖) (z : Space K hK) :
    ‖restrict hK h hT z‖ ≤ ‖z‖ := by
  rw [norm_restrict, ← (realize hK h).norm_map z]
  exact hc _ (realize_mem_span hK h z)

/-- Isometry on the span descends to isometry on the reconstructed space. -/
theorem norm_restrict_eq (hT : Preserves v T)
    (hc : ∀ x ∈ Submodule.span ℂ (Set.range v), ‖T x‖ = ‖x‖) (z : Space K hK) :
    ‖restrict hK h hT z‖ = ‖z‖ := by
  rw [norm_restrict, ← (realize hK h).norm_map z]
  exact hc _ (realize_mem_span hK h z)

/-- The descended operator is symmetric exactly when the operator is symmetric on the span. -/
theorem restrict_isSymmetric_iff (hT : Preserves v T) :
    (restrict hK h hT).IsSymmetric ↔
      ∀ x ∈ Submodule.span ℂ (Set.range v), ∀ y ∈ Submodule.span ℂ (Set.range v),
        ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := by
  constructor
  · intro hs x hx y hy
    have e := hs ((spanEquiv hK h).symm ⟨x, hx⟩) ((spanEquiv hK h).symm ⟨y, hy⟩)
    rw [inner_restrict, ← (realize hK h).inner_map_map, realize_restrict] at e
    simpa using e
  · intro hs z w
    rw [inner_restrict, ← (realize hK h).inner_map_map, realize_restrict]
    exact hs _ (realize_mem_span hK h z) _ (realize_mem_span hK h w)

omit h in
theorem pairing_twisted (x y : Coefficients hK) :
    pairing (twisted v T) x y = ⟪synth hK v x, T (synth hK v y)⟫_ℂ := by
  rw [synth_apply, synth_apply, map_sum, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, map_smul, pairing, dotProduct,
    mulVec, twisted, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change (starRingEnd ℂ) ((x : ι → ℂ) i) * (⟪v i, T (v j)⟫_ℂ * (y : ι → ℂ) j) = _
  ring

theorem pairing_twisted_restrict (hT : Preserves v T) (x y : Coefficients hK) :
    pairing (twisted v T) x y = ⟪mk K hK x, restrict hK h hT (mk K hK y)⟫_ℂ := by
  rw [pairing_twisted, inner_restrict, realize_mk, realize_mk]

/-- The twisted kernel is Hermitian exactly when the descended operator is symmetric. -/
theorem twisted_isHermitian_iff (hT : Preserves v T) :
    (twisted v T).IsHermitian ↔ (restrict hK h hT).IsSymmetric := by
  classical
  constructor
  · intro hh z w
    obtain ⟨x, rfl⟩ := mk_surjective _ _ z
    obtain ⟨y, rfl⟩ := mk_surjective _ _ w
    rw [← inner_conj_symm, ← pairing_twisted_restrict hK h hT y x,
      ← pairing_twisted_restrict hK h hT x y]
    unfold Coefficients at x y
    change star (star y ⬝ᵥ (twisted v T *ᵥ x)) = star x ⬝ᵥ (twisted v T *ᵥ y)
    rw [← star_dotProduct, star_mulVec, hh.eq, dotProduct_mulVec]
  · intro hs
    ext i j
    have hij := hs (feature K hK i) (feature K hK j)
    rw [← inner_conj_symm] at hij
    have e : ∀ a b : ι,
        ⟪feature K hK a, restrict hK h hT (feature K hK b)⟫_ℂ = twisted v T a b := by
      intro a b
      rw [inner_restrict, realize_feature, realize_feature]; rfl
    rw [e, e] at hij
    simpa [Matrix.conjTranspose_apply] using hij

/-- The twisted kernel is positive semidefinite exactly when the descended operator is
positive. -/
theorem twisted_posSemidef_iff (hT : Preserves v T) :
    (twisted v T).PosSemidef ↔ (restrict hK h hT).IsPositive := by
  rw [posSemidef_iff_dotProduct_mulVec, twisted_isHermitian_iff hK h hT,
    LinearMap.isPositive_iff]
  refine and_congr_right fun hs => ?_
  constructor
  · intro hp z
    obtain ⟨x, rfl⟩ := mk_surjective _ _ z
    rw [hs, ← pairing_twisted_restrict hK h hT x x]
    exact hp x
  · intro hp x
    have e := hp (mk K hK x)
    rw [hs, ← pairing_twisted_restrict hK h hT x x] at e
    exact e

include h in
/-- An operator with matrix `A` in the family has twisted kernel `K * A`. -/
theorem twisted_eq_mul (A : Matrix ι ι ℂ) (hA : ∀ j, T (v j) = ∑ i, A i j • v i) :
    twisted v T = K * A := by
  subst h
  ext i j
  rw [Matrix.mul_apply]
  simp only [twisted, of_apply, hA, inner_sum, inner_smul_right, gram_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Positivity of the twisted kernel on the span, with no invariance assumed. -/
theorem twisted_posSemidef_iff_span :
    (twisted v T).PosSemidef ↔
      (twisted v T).IsHermitian ∧
        ∀ x ∈ Submodule.span ℂ (Set.range v), 0 ≤ ⟪x, T x⟫_ℂ := by
  have hG := posSemidef_gram ℂ v
  rw [posSemidef_iff_dotProduct_mulVec]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hp x hx
    rw [← range_synth hG] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [← pairing_twisted hG c c]
    exact hp c
  · intro hp c
    have e := hp (synth hG v c) (by rw [← range_synth hG]; exact ⟨c, rfl⟩)
    rwa [← pairing_twisted hG c c] at e

end Operator

end SKEFTHawking.FiniteGramReconstruction
