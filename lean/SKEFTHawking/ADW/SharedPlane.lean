import SKEFTHawking.ADW.SimplicialSource
import SKEFTHawking.ADW.SimplicialExchange

/-!
# A shared-site obstruction for closed time halves

Insert the product of all four diagonal pairs on each selected site.
The two closed halves share a site, so one diagonal vanishes. The complementary
product fills every site exactly once, so the mixed numerator survives.
The final test uses the integrated normalization and assumes it is nonzero.
Only the two decisive integrands need evaluation. They are constant for any
link dependence of the graded coefficients. This is a kinematic test on a
specified even probe space. It does not identify a particular action or link
reflection, or address disjoint halves, a smaller seam algebra or a physical
transfer matrix. Only site labels and the exterior algebra use the torus API.
-/
namespace SKEFTHawking.ADW.SharedPlane
open FiniteGrassmannCoframe FiniteGrassmannDiracBerezin FiniteGrassmannEvaluation
open SimplicialSelection Matrix MeasureTheory
open scoped IsMulCommutative ComplexOrder ComplexConjugate
noncomputable section
variable {L : Torus}

def localWord (x : Site L) : bilinearAlgebra L :=
  ∏ i : Fin 4, rowFactor L (x,i) (Pi.basisFun ℂ (Fermion L) (x,i))

def probe (S : Finset (Site L)) : Grassmann L :=
  (bilinearAlgebra L).val (∏ x ∈ S, localWord x)

theorem local_sq (x : Site L) : localWord x ^ 2 = 0 := by
  unfold localWord
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4)) (rowFactor_square _ _ _)

theorem overlap (S T : Finset (Site L)) {x : Site L} (hs : x ∈ S) (ht : x ∈ T) :
    probe S * probe T = 0 := by
  classical
  unfold probe
  rw [← map_mul, ← Finset.mul_prod_erase S _ hs, ← Finset.mul_prod_erase T _ ht,
    mul_mul_mul_comm, ← pow_two, local_sq, zero_mul, map_zero]

theorem full : probe (Finset.univ : Finset (Site L)) =
    (sourceBasis L).ExteriorAlgebra Finset.univ := by
  rw [← diagonal_source_top]
  change _ = (bilinearAlgebra L).val (∏ p, rowFactor L p (Pi.basisFun ℂ (Fermion L) p))
  rw [Fintype.prod_prod_type]
  rfl

theorem full_grade : probe (Finset.univ : Finset (Site L)) ∈ grade L (8 * volume L) := by
  rw [full, ← diagonal_source_top]
  have h := weighted_product_grade L Finset.univ
    (fun p ↦ rowFactor L p (Pi.basisFun ℂ (Fermion L) p)) (fun _ ↦ 1)
    (fun p _ ↦ rowFactor_grade _ _ _)
  change (bilinearAlgebra L).val (∏ p, rowFactor L p (Pi.basisFun ℂ (Fermion L) p)) ∈ _
  simpa [Fermion, FiniteGrassmannCoframe.volume, show ∀ a : ℕ, 2 * (a * 4) = 8 * a by intro a; omega] using h

theorem complementary (S : Finset (Site L)) :
    probe S * probe Sᶜ = probe Finset.univ := by
  unfold probe
  rw [← map_mul, Finset.prod_mul_prod_compl]

theorem insertion (S : Finset (Site L)) {Q E : Grassmann L}
    (hq : Q ∈ grade L 4) (he : E ∈ grade L 8) (cut : ℕ) :
    berezin L (probe S * probe Sᶜ * nilExp cut (Q + E)) = 1 := by
  rw [complementary, nilExp, Finset.mul_sum, Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [full, berezin_top]
  · intro k _ hk
    rw [mul_smul_comm, overfull hq he k full_grade (by omega), smul_zero]

/-- A scalar source of degree two does not change this coefficient. -/
theorem top_source (S : Finset (Site L)) {Q E B : Grassmann L}
    (hq : Q ∈ grade L 4) (he : E ∈ grade L 8) (hb : B ∈ grade L 2)
    (cut n : ℕ) (t : ℝ) :
    inserted cut n Q E B (probe S * probe Sᶜ) t = 1 := by
  have ht : probe (Finset.univ : Finset (Site L)) * nilExp n ((t:ℂ) • B) = probe Finset.univ := by
    rw [nilExp, Finset.mul_sum, Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp
    intro j _ hj
    have hh := SetLike.mul_mem_graded (full_grade (L := L))
      (power_grade L _ ((grade L 2).smul_mem (t : ℂ) hb) j)
    rw [grade_above_dimension L _ (by omega), Submodule.mem_bot] at hh
    rw [mul_smul_comm, hh, smul_zero]
  rw [inserted, complementary, ht, ← complementary S, insertion S hq he]

/-- A PSD matrix cannot have a zero diagonal with a nonzero entry on its row. -/
theorem bad_minor (C : Matrix (Fin 2) (Fin 2) ℂ) (h : C 0 0 = 0) (hm : C 0 1 ≠ 0) :
    ¬ C.PosSemidef := by
  intro hp
  have hd := (Complex.nonneg_iff.mp hp.det_nonneg).1
  have hr : C 1 0 = conj (C 0 1) := (hp.isHermitian.apply 1 0).symm
  rw [det_fin_two, h, zero_mul, zero_sub, hr, Complex.mul_conj, Complex.neg_re,
    Complex.ofReal_re] at hd
  exact (neg_neg_of_pos (Complex.normSq_pos.mpr hm)).not_ge hd

/-- Let T be the positive half and S its reflection. A nonzero multiple of
the S word pairs to zero with the T word but nontrivially with the Sᶜ word.
For a cover Sᶜ ⊆ T. The other matrix entries are unrestricted. -/
theorem no_positive {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S T : Finset (Site L)) (hshare : (S ∩ T).Nonempty)
    (q e : Ω → Grassmann L) (hq : ∀ w, q w ∈ grade L 4) (he : ∀ w, e w ∈ grade L 8)
    (b : Ω → Grassmann L) (hb : ∀ w, b w ∈ grade L 2)
    (cut n : ℕ) (t : ℝ) (α Z : ℂ) (ha : α ≠ 0) (hz : Z ≠ 0)
    (C : Matrix (Fin 2) (Fin 2) ℂ) :
    let entry := fun U ↦ (∫ w, inserted cut n (q w) (e w) (b w) ((α • probe S) * probe U) t ∂μ) / Z
    C 0 0 = entry T → C 0 1 = entry Sᶜ → ¬ C.PosSemidef := by
  intro entry h0 h1
  obtain ⟨x,hx⟩ := hshare
  obtain ⟨hs,ht⟩ := Finset.mem_inter.mp hx
  apply bad_minor
  · rw [h0]
    simp [entry, inserted, overlap S T hs ht]
  · rw [h1]
    have hi (w) : inserted cut n (q w) (e w) (b w) ((α • probe S) * probe Sᶜ) t = α := by
      simpa [inserted] using congrArg (α • ·) (top_source S (hq w) (he w) (hb w) cut n t)
    simp only [entry, hi]
    simp [ha, hz]

/-- The two probes really belong to the indicated positive test family. -/
theorem closed_halves {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S T : Finset (Site L)) (hshare : (S ∩ T).Nonempty) (hcover : S ∪ T = Finset.univ)
    (q e : Ω → Grassmann L) (hq : ∀ w, q w ∈ grade L 4) (he : ∀ w, e w ∈ grade L 8)
    (b : Ω → Grassmann L) (hB : ∀ w, b w ∈ grade L 2)
    (cut n : ℕ) (t : ℝ) (Θ : Grassmann L → Grassmann L) (α Z : ℂ) (ha : α ≠ 0) (hz : Z ≠ 0)
    (hΘ : Θ (probe T) = α • probe S) :
    ∃ U : Finset (Site L), U ⊆ T ∧
      ¬ (Matrix.of (fun i j : Fin 2 ↦
        (∫ w, inserted cut n (q w) (e w) (b w)
          (Θ (probe (![T, U] i)) * probe (![T, U] j)) t ∂μ) / Z)).PosSemidef := by
  refine ⟨Sᶜ, ?_, ?_⟩
  · intro x hx
    have ht : x ∈ S ∪ T := hcover.symm ▸ Finset.mem_univ x
    exact (Finset.mem_union.mp ht).resolve_left (Finset.mem_compl.mp hx)
  · apply no_positive μ S T hshare q e hq he b hB cut n t α Z ha hz
    · simp [Matrix.of_apply, hΘ]
    · simp [Matrix.of_apply, hΘ]

theorem reflect_prod {ι : Type} (Θ : Grassmann L → Grassmann L)
    (h1 : Θ 1 = 1) (hm : ∀ x y, Θ (x*y) = Θ y * Θ x)
    (s : Finset ι) (f g : ι → bilinearAlgebra L)
    (h : ∀ i, Θ (f i) = (g i : Grassmann L)) :
    Θ ((bilinearAlgebra L).val (∏ i ∈ s, f i)) =
      (bilinearAlgebra L).val (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, map_mul, hm, ih,
      mul_comm (g i), map_mul]
    rw [show Θ ((bilinearAlgebra L).val (f i)) = (bilinearAlgebra L).val (g i) from h i]

/-- Swapping the barred and unbarred generators and reversing products
preserves each complete site block, up to its reflected site. -/
theorem reflect_probe (Θ : Grassmann L → Grassmann L)
    (h1 : Θ 1 = 1) (hm : ∀ x y, Θ (x*y) = Θ y * Θ x)
    (σ : Equiv.Perm (Site L)) (π : Equiv.Perm (Fin 4))
    (hp : ∀ x i, Θ (psi L x i) = barpsi L (σ x) (π i))
    (hb : ∀ x i, Θ (barpsi L x i) = psi L (σ x) (π i)) (T : Finset (Site L)) :
    Θ (probe T) = probe (T.map σ.toEmbedding) := by
  unfold probe
  rw [Finset.prod_map]
  apply reflect_prod Θ h1 hm
  intro x
  unfold localWord
  rw [← Equiv.prod_comp π (fun j ↦ rowFactor L (σ.toEmbedding x,j)
    (Pi.basisFun ℂ (Fermion L) (σ.toEmbedding x,j)))]
  refine reflect_prod Θ h1 hm (Finset.univ : Finset (Fin 4))
    (fun i ↦ rowFactor L (x,i) (Pi.basisFun ℂ (Fermion L) (x,i)))
    (fun i ↦ rowFactor L (σ x,π i) (Pi.basisFun ℂ (Fermion L) (σ x,π i))) ?_
  intro i
  rw [rowFactor_basis, rowFactor_basis]
  change Θ (barpsi L x i * psi L x i) = barpsi L (σ x) (π i) * psi L (σ x) (π i)
  rw [hm,hp,hb]

/-- For two exchanged tips and a third, fixed site, test the entire closed
positive half and just its tip. No simplicial adjacency assumption enters. -/
theorem suspension {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p m x : Site L) (hpm : p ≠ m) (hxp : x ≠ p) (hxm : x ≠ m)
    (q e : Ω → Grassmann L) (hq : ∀ w, q w ∈ grade L 4) (he : ∀ w, e w ∈ grade L 8)
    (b : Ω → Grassmann L) (hB : ∀ w, b w ∈ grade L 2)
    (cut n : ℕ) (t : ℝ) (Θ : Grassmann L → Grassmann L) (π : Equiv.Perm (Fin 4))
    (h1 : Θ 1 = 1) (hm : ∀ a b, Θ (a*b) = Θ b * Θ a)
    (hp : ∀ y i, Θ (psi L y i) = barpsi L (Equiv.swap p m y) (π i))
    (hb : ∀ y i, Θ (barpsi L y i) = psi L (Equiv.swap p m y) (π i))
    (Z : ℂ) (hz : Z ≠ 0) :
    let F := ![probe ({m}ᶜ), probe {p}]
    p ∈ ({m}ᶜ : Finset (Site L)) ∧ ¬ (Matrix.of (fun i j : Fin 2 ↦
      (∫ w, inserted cut n (q w) (e w) (b w) (Θ (F i) * F j) t ∂μ) / Z)).PosSemidef := by
  intro F
  have ht : ({m}ᶜ : Finset (Site L)).map (Equiv.swap p m).toEmbedding = {p}ᶜ := by
    ext y
    rw [Finset.mem_map_equiv]
    simp only [Finset.mem_compl, Finset.mem_singleton, Equiv.symm_apply_eq, Equiv.swap_apply_right]
  have hf : Θ (F 0) = probe {p}ᶜ := by
    change Θ (probe ({m}ᶜ)) = _
    rw [reflect_probe Θ h1 hm _ π hp hb, ht]
  have hx : (({p}ᶜ : Finset (Site L)) ∩ {m}ᶜ).Nonempty := ⟨x, by simp [hxp,hxm]⟩
  have hin : p ∈ ({m}ᶜ : Finset (Site L)) := by simp [hpm]
  refine ⟨hin, ?_⟩
  apply no_positive μ _ _ hx q e hq he b hB cut n t 1 Z one_ne_zero hz
  · simp only [Matrix.of_apply, hf, one_smul]
    rfl
  · simp only [Matrix.of_apply, hf, one_smul, compl_compl]
    rfl

/-- Construct the conjugate-linear product reversal on the exterior algebra. -/
theorem reflect_exists (r : Equiv.Perm (Gen L)) (hr : Function.Involutive r) :
    ∃ Θ : Grassmann L → Grassmann L, Θ 1 = 1 ∧
      (∀ x y, Θ (x*y) = Θ y * Θ x) ∧ (∀ x y, Θ (x+y) = Θ x + Θ y) ∧
      (∀ (c : ℂ) x, Θ (c • x) = conj c • Θ x) ∧
      Function.Involutive Θ ∧ (∀ i, Θ (theta L i) = theta L (r i)) := by
  let R : Coordinate L → Coordinate L := fun x i ↦ conj (x (r i))
  have hR : Function.Involutive R := by intro x; funext j; simp [R, hr j]
  letI := Algebra.compHom (Grassmann L)ᵐᵒᵖ (starRingEnd ℂ)
  letI : Module ℂ (Grassmann L)ᵐᵒᵖ := Module.compHom (Grassmann L)ᵐᵒᵖ (starRingEnd ℂ)
  let f : Coordinate L →ₗ[ℂ] (Grassmann L)ᵐᵒᵖ :=
    { toFun := fun x ↦ MulOpposite.op (ExteriorAlgebra.ι ℂ (R x))
      map_add' := by
        intro x y
        have he : R (x+y) = R x + R y := by ext i; simp [R]
        rw [he, map_add, MulOpposite.op_add]
      map_smul' := by
        intro c x
        have he : R (c • x) = conj c • R x := by ext i; simp [R]
        rw [he, map_smul]
        rfl }
  have hf (x) : f x * f x = 0 := by
    apply MulOpposite.unop_injective
    exact ExteriorAlgebra.ι_sq_zero (R x)
  let φ := ExteriorAlgebra.lift (M := Coordinate L) (A := (Grassmann L)ᵐᵒᵖ) ℂ ⟨f, hf⟩
  let Θ (z : Grassmann L) := MulOpposite.unop (φ z)
  have h1 : Θ 1 = 1 := by simp [Θ]
  have hm (x y) : Θ (x*y) = Θ y * Θ x := by simp [Θ]
  have ha (x y) : Θ (x+y) = Θ x + Θ y := by simp [Θ]
  have hs (c : ℂ) (x) : Θ (c • x) = conj c • Θ x := by
    unfold Θ
    exact congrArg MulOpposite.unop (φ.toLinearMap.map_smul c x)
  have ht (x : Coordinate L) : Θ (ExteriorAlgebra.ι ℂ x) = ExteriorAlgebra.ι ℂ (R x) := by
    unfold Θ φ
    rw [ExteriorAlgebra.lift_ι_apply]
    rfl
  refine ⟨Θ, h1, hm, ha, hs, ?_, ?_⟩
  · intro z
    induction z using ExteriorAlgebra.induction with
    | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, hs, hs, h1, h1, starRingEnd_apply, starRingEnd_apply, star_star]
    | ι x => rw [ht, ht, hR x]
    | mul a b a' b' => rw [hm,hm,a',b']
    | add a b a' b' => rw [ha,ha,a',b']
  · intro i
    unfold theta
    rw [ht]
    congr 1
    funext j
    have he : r j = i ↔ j = r i := by
      exact ⟨fun h ↦ (hr j).symm.trans (congrArg r h), fun h ↦ (congrArg r h).trans (hr i)⟩
    simp [R, Pi.basisFun_apply, Pi.single_apply, he]

/-- The full scalar source at unit strength gives a nonzero normalization
without interactions. This is a control, not a claim about interacting weights. -/
theorem scalar_control (L : Torus) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cut : ℕ) :
    integrated (L := L) μ 0 0 (fun _ ↦ scalarSource L) 1 cut
      (4 * FiniteGrassmannCoframe.volume L) 1 = 1 := by
  simp only [integrated, inserted, scalarSource_identity, Pi.one_apply, Pi.zero_apply,
    Complex.ofReal_one, one_smul, one_mul, add_zero, nilExp_zero, mul_one, berezin_nilExp_det,
    Matrix.det_one]
  simp

/-- Exchange upper and lower two-component blocks. -/
def spinSwap : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

/-- A concrete involutive reflection with two exchanged tips. This is an
algebraic test of the indicated time support, independent of link dynamics. -/
theorem tip_reflection (p m x : Site L) (hpm : p ≠ m) (hxp : x ≠ p) (hxm : x ≠ m) :
    ∃ Θ : Grassmann L → Grassmann L, Θ 1 = 1 ∧
      (∀ a b, Θ (a*b) = Θ b * Θ a) ∧ (∀ a b, Θ (a+b) = Θ a + Θ b) ∧
      (∀ (c : ℂ) a, Θ (c • a) = conj c • Θ a) ∧ Function.Involutive Θ ∧
      (∀ y i, Θ (psi L y i) = barpsi L (Equiv.swap p m y) (spinSwap i)) ∧
      (∀ y i, Θ (barpsi L y i) = psi L (Equiv.swap p m y) (spinSwap i)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (q e : Ω → Grassmann L), (∀ w, q w ∈ grade L 4) → (∀ w, e w ∈ grade L 8) →
        ∀ (b : Ω → Grassmann L), (∀ w, b w ∈ grade L 2) →
        ∀ (cut n : ℕ) (t : ℝ), integrated μ q e b 1 cut n t ≠ 0 →
        let F := ![probe ({m}ᶜ), probe {p}]
        ¬ (Matrix.of (fun i j : Fin 2 ↦
          normalized μ q e b (fun _ ↦ Θ (F i)) (fun _ ↦ F j) cut n t)).PosSemidef := by
  let r : Equiv.Perm (Gen L) := Equiv.prodCongr (Equiv.swap p m)
    ((Equiv.sumCongr spinSwap spinSwap).trans (Equiv.sumComm _ _))
  have hi : Function.Involutive r := by
    have hπ : ∀ i, spinSwap (spinSwap i) = i := by decide
    rintro ⟨y,i|i⟩ <;> simp [r, hπ]
  obtain ⟨Θ,h1,hm,ha,hs,hinv,hg⟩ := reflect_exists r hi
  have hp (y i) : Θ (psi L y i) = barpsi L (Equiv.swap p m y) (spinSwap i) :=
    hg (y, Sum.inl i)
  have hb (y i) : Θ (barpsi L y i) = psi L (Equiv.swap p m y) (spinSwap i) :=
    hg (y, Sum.inr i)
  refine ⟨Θ,h1,hm,ha,hs,hinv,hp,hb,?_⟩
  intro Ω _ μ _ q e hq he b hB cut n t hz
  exact (suspension μ p m x hpm hxp hxm q e hq he b hB cut n t Θ spinSwap h1 hm hp hb _ hz).2

end
end SKEFTHawking.ADW.SharedPlane
