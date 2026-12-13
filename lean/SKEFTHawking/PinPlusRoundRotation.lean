import SKEFTHawking.PinPlusRoundSurface

/-!
# Coordinate plane rotations of the round cover

Rotate the Euclidean sphere, transport its surface measure to the split coordinates,
and compute the resulting infinitesimal angular fields. The construction needs no
choice of orientation on the quotient.
-/

namespace SKEFTHawking.PinPlusRoundRotation
open PinPlusSymbol.Deck PinPlusSpinorRestriction PinPlusPolynomialSpan
open PinPlusAngularOperator SymTFT MeasureTheory
open scoped Pointwise
noncomputable section

def unit : Fin 5 → R5 := Fin.cases (1, 0) (fun i ↦ (0, Pi.single i 1))

def coord (p : UnitSphere) : Fin 5 → ℝ := Fin.cases p.val.1 p.val.2

private def plane (i j : Fin 5) (t : ℝ) : E5 →ₗ[ℝ] E5 where
  toFun x := x + ((Real.cos t - 1) * x i - Real.sin t * x j) • EuclideanSpace.single i 1 +
    (Real.sin t * x i + (Real.cos t - 1) * x j) • EuclideanSpace.single j 1
  map_add' x y := by simp only [PiLp.add_apply, mul_add, add_smul, sub_smul]; abel
  map_smul' a x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
    congr 3 <;> ring

private theorem plane_norm (i j : Fin 5) (hij : i ≠ j) (t : ℝ) (x : E5) :
    ‖plane i j t x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [plane, LinearMap.coe_mk, AddHom.coe_mk, norm_add_sq_real, inner_add_left,
    real_inner_smul_right, PiLp.smul_apply, smul_zero, EuclideanSpace.inner_single_right,
    PiLp.single_apply, if_neg hij.symm, starRingEnd_apply, star_trivial, norm_smul,
    PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs, one_mul]
  linear_combination ((x i)^2 + (x j)^2) * Real.sin_sq_add_cos_sq t

private def iso (i j : Fin 5) (hij : i ≠ j) (t : ℝ) : E5 ≃ₗᵢ[ℝ] E5 :=
  (⟨plane i j t, plane_norm i j hij t⟩ : E5 →ₗᵢ[ℝ] E5).toLinearIsometryEquiv rfl

private def turn (e : E5 ≃ₗᵢ[ℝ] E5) (p : S4) : S4 :=
  ⟨e p.val, by simp⟩

private theorem turn_preserving (e : E5 ≃ₗᵢ[ℝ] E5) :
    MeasurePreserving (turn e) round round := by
  have hm : Measurable (turn e) :=
    (show Continuous (turn e) by unfold turn; fun_prop).measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs]
  congr 1
  let A := Set.Ioo (0 : ℝ) 1
  have he : A • (Subtype.val '' (turn e ⁻¹' s)) = e ⁻¹' (A • (Subtype.val '' s) : Set E5) := by
    ext y
    constructor
    · rintro ⟨t, ht, _, ⟨z, hz, rfl⟩, rfl⟩
      exact Set.mem_smul.mpr ⟨t, ht, (turn e z).val, ⟨turn e z, hz, rfl⟩, (map_smul e t z.val).symm⟩
    · intro h
      obtain ⟨t, ht, _, ⟨z, hz, rfl⟩, he⟩ := Set.mem_smul.mp h
      have hinv : turn e (turn e.symm z) = z := Subtype.ext (e.apply_symm_apply z.val)
      refine Set.mem_smul.mpr ⟨t, ht, (turn e.symm z).val,
        ⟨turn e.symm z, by simpa only [Set.mem_preimage, hinv] using hz, rfl⟩, ?_⟩
      apply e.injective
      change e (t • e.symm z.val) = _
      rw [map_smul, e.apply_symm_apply]
      exact he
  rw [he, e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding]

private def unpack : E5 →ₗ[ℝ] R5 where
  toFun x := (x 0, fun k ↦ x k.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem unpack_single (i : Fin 5) : unpack (EuclideanSpace.single i 1) = unit i := by
  have hu (v : E5) : unpack v = (v 0, fun k ↦ v k.succ) := rfl
  rw [hu]
  cases i using Fin.cases <;> ext <;> simp [unit, Pi.single_apply]

private theorem coord_split (p : UnitSphere) (i : Fin 5) :
    (splitSphere.symm p).val i = coord p i := by
  cases i using Fin.cases <;> simp [splitSphere, coord]

private def act (i j : Fin 5) (hij : i ≠ j) (t : ℝ) (p : UnitSphere) : UnitSphere :=
  splitSphere (turn (iso i j hij t) (splitSphere.symm p))

private theorem act_val (i j : Fin 5) (hij : i ≠ j) (t : ℝ) (p : UnitSphere) :
    (act i j hij t p).val = p.val +
      ((Real.cos t - 1) * coord p i - Real.sin t * coord p j) • unit i +
      (Real.sin t * coord p i + (Real.cos t - 1) * coord p j) • unit j := by
  change unpack (plane i j t (splitSphere.symm p).val) = _
  have h : unpack (splitSphere.symm p).val = p.val :=
    congrArg Subtype.val (splitSphere.apply_symm_apply p)
  simp only [plane, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
    unpack_single, coord_split, h]


private theorem coord_cont (i : Fin 5) : Continuous (fun p ↦ coord p i) := by
  cases i using Fin.cases <;> simp [coord] <;> fun_prop

private theorem act_cont (i j : Fin 5) (hij : i ≠ j) :
    Continuous (Function.uncurry (act i j hij)) := by
  rw [continuous_induced_rng]
  simp only [Function.comp_def, Function.uncurry, act_val]
  have hi : Continuous (fun z : ℝ × UnitSphere ↦ coord z.2 i) := (coord_cont i).comp continuous_snd
  have hj : Continuous (fun z : ℝ × UnitSphere ↦ coord z.2 j) := (coord_cont j).comp continuous_snd
  fun_prop

private theorem act_preserving (i j : Fin 5) (hij : i ≠ j) (t : ℝ) :
    MeasurePreserving (act i j hij t) surface surface := by
  have hm : Measurable (act i j hij t) :=
    ((act_cont i j hij).comp (continuous_const.prodMk continuous_id)).measurable
  refine ⟨hm, ?_⟩
  unfold surface
  rw [Measure.map_map hm split_continuous.measurable]
  have he : act i j hij t ∘ splitSphere = splitSphere ∘ turn (iso i j hij t) := by
    ext p : 1
    simp [act]
  rw [he, ← Measure.map_map split_continuous.measurable (turn_preserving _).measurable,
    (turn_preserving _).map_eq]

private def speed (i j : Fin 5) (t : ℝ) (p : UnitSphere) : R5 :=
  (-Real.sin t * coord p i - Real.cos t * coord p j) • unit i +
  (Real.cos t * coord p i + -Real.sin t * coord p j) • unit j

private theorem speed_cont (i j : Fin 5) : Continuous (Function.uncurry (speed i j)) := by
  have hi : Continuous (fun z : ℝ × UnitSphere ↦ coord z.2 i) := (coord_cont i).comp continuous_snd
  have hj : Continuous (fun z : ℝ × UnitSphere ↦ coord z.2 j) := (coord_cont j).comp continuous_snd
  unfold Function.uncurry speed
  fun_prop

private theorem act_deriv (i j : Fin 5) (hij : i ≠ j) (p : UnitSphere) (t : ℝ) :
    HasDerivAt (fun s ↦ (act i j hij s p).val) (speed i j t p) t := by
  simp only [act_val]
  have hc := (Real.hasDerivAt_cos t).sub_const 1
  have hs := Real.hasDerivAt_sin t
  exact ((((hc.mul_const (coord p i)).sub (hs.mul_const (coord p j))).smul_const
    (unit i)).const_add p.val).add
    (((hs.mul_const (coord p i)).add (hc.mul_const (coord p j))).smul_const (unit j))

/-- Round measure-preserving rotations with infinitesimal generator
`xᵢ ∂ⱼ - xⱼ ∂ᵢ` in the split coordinates of the spinor tower. -/
theorem exists_rotation (i j : Fin 5) (hij : i ≠ j) :
    ∃ (r : ℝ → UnitSphere → UnitSphere) (v : ℝ → UnitSphere → R5),
      (∀ p, r 0 p = p) ∧ (∀ t, MeasurePreserving (r t) surface surface) ∧
      Continuous (Function.uncurry r) ∧ Continuous (Function.uncurry v) ∧
      (∀ p t, HasDerivAt (fun s ↦ (r s p).val) (v t p) t) ∧
      (∀ p, v 0 p = coord p i • unit j - coord p j • unit i) := by
  refine ⟨act i j hij, speed i j, ?_, act_preserving i j hij,
    act_cont i j hij, speed_cont i j, act_deriv i j hij, ?_⟩
  · intro p
    apply Subtype.ext
    simp [act_val]
  · intro p
    simp [speed, sub_eq_add_neg, add_comm]

end
end SKEFTHawking.PinPlusRoundRotation
