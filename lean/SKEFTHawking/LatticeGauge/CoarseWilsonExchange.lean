import SKEFTHawking.LatticeGauge.CoarseWilson
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Simultaneous vertical layer resampling

Exchange selected links with independent Haar replicas before tilting the
joint law. At each anchor the two outgoing vertical faces depend on a single
time layer of vertical links. No horizontal independence is assumed.
-/

open MeasureTheory ProbabilityTheory
open SKEFTHawking.ADW.FiniteGrassmannCoframe (SU2)
open SKEFTHawking.ADW.FiniteGrassmannDiracBerezin (su2Haar)

noncomputable section

namespace SKEFTHawking.LatticeGauge.CoarseWilson

open GaussianField (FinLatticeSites)

variable {L n : ℕ} [NeZero L]

/-- Horizontal background with all vertical links read from a replica. -/
def splice (H z : Field L) : Field L := fun l ↦ if l.dir = 2 then z l else H l

/-- Joint log weight of the two outgoing vertical faces of a site. -/
def starWeight (βv : ℝ) (x : FinLatticeSites 3 L) (H z : Field L) : ℝ :=
  let D := fun p ↦ 2 - (Matrix.trace (plaquetteHolonomy (G := SU2) (splice H z) p).val).re
  (-βv) * (D ⟨x, 0, 2, by decide⟩ + D ⟨x, 1, 2, by decide⟩)

/-- Log weight of one full periodic layer, with the background held fixed. -/
def layerWeight (βv : ℝ) (t : ZMod L) (H z : Field L) : ℝ :=
  ∑ x : FinLatticeSites 3 L, if x 2 = t then starWeight βv x H z else 0

private theorem cont_layer (βv : ℝ) (t : ZMod L) :
    Continuous (Function.uncurry (layerWeight βv t)) := by
  have hc : Continuous (Function.uncurry (splice (L := L))) := by
    apply continuous_pi
    intro l
    simp only [Function.uncurry, splice]
    split <;> fun_prop
  have hch : Continuous FiniteRarity.chord :=
    ADW.QuaternionSU2Sphere.sphereHomeomorphSU2.symm.continuous.dist continuous_const
  apply continuous_finsetSum
  intro x _
  by_cases h : x 2 = t
  · simp only [h, ↓reduceIte, starWeight, FiniteRarity.trace_deficit, plaquetteHolonomy]
    unfold Function.uncurry at hc
    fun_prop
  · simp only [h, ↓reduceIte]
    exact continuous_const

variable [Fintype (LatticeLink 3 L)]

private abbrev base (L : ℕ) [Fintype (LatticeLink 3 L)] : Measure (Field L) :=
  Measure.pi fun _ ↦ su2Haar

private theorem partition_cont (βv : ℝ) (t : ZMod L) :
    Continuous (fun H ↦ ∫ z, Real.exp (layerWeight βv t H z) ∂base L) := by
  simpa only [setIntegral_univ] using
    (continuous_parametric_integral_of_continuous (μ := base L)
      (f := fun H z ↦ Real.exp (layerWeight βv t H z)) (Real.continuous_exp.comp (cont_layer βv t)) isCompact_univ)

/-- Conditional layer kernel. Unused coordinates in the replica retain Haar law. -/
def layerKernel (βv : ℝ) (t : ZMod L) : Kernel (Field L) (Field L) where
  toFun H := (base L).tilted (layerWeight βv t H)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [tilted_apply' _ _ hs]
    apply Measurable.lintegral_prod_right
    exact ((Real.continuous_exp.comp (cont_layer βv t)).measurable.div
      ((partition_cont βv t).measurable.comp measurable_fst)).ennreal_ofReal

theorem layerKernel_apply (βv : ℝ) (t : ZMod L) (H : Field L) :
    layerKernel βv t H =
      (Measure.pi fun _ ↦ su2Haar).tilted (layerWeight βv t H) := rfl

instance layerKernel_markov (βv : ℝ) (t : ZMod L) : IsMarkovKernel (layerKernel βv t) := by
  refine ⟨fun H ↦ isProbabilityMeasure_tilted ?_⟩
  exact ((Real.continuous_exp.comp (cont_layer βv t)).comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)


section Swap

variable (o : FinLatticeSites 3 L)

private abbrev timeAt (i : Fin n) := (vertical o i.val (0, 0)).site 2

private abbrev Joint (L n : ℕ) := Field L × (Fin n → Field L)

private def swapLayers (p : Joint L n) : Joint L n :=
  (refresh o p.1 p.2, fun i l ↦
    if l.dir = 2 ∧ l.site 2 = timeAt o i then p.1 l else p.2 i l)

omit [NeZero L] [Fintype (LatticeLink 3 L)] in
private theorem read_main (hn : n ≤ L) (l : LatticeLink 3 L) :
    (∀ p : Joint L n, (swapLayers o p).1 l = p.1 l) ∨
    ∃ i : Fin n, (l.dir = 2 ∧ l.site 2 = timeAt o i) ∧
      ∀ p : Joint L n, (swapLayers o p).1 l = p.2 i l := by
  by_cases hd : l.dir = 2
  · by_cases ht : ∃ i : Fin n, timeAt o i = l.site 2
    · obtain ⟨i, hi⟩ := ht
      refine Or.inr ⟨i, ⟨hd, hi.symm⟩, fun p ↦ ?_⟩
      simp only [swapLayers, refresh, hd, ↓reduceIte, ← hi]
      exact congrFun ((distinct_times o hn).extend_apply p.2 (fun _ ↦ p.1) i) l
    · left
      intro p
      simp only [swapLayers, refresh, hd, ↓reduceIte]
      exact congrFun (Function.extend_apply' p.2 (fun _ ↦ p.1) _ ht) l
  · left
    intro p
    simp [swapLayers, refresh, hd]

omit [NeZero L] [Fintype (LatticeLink 3 L)] in
private theorem swap_twice (hn : n ≤ L) :
    Function.Involutive (swapLayers (n := n) o) := by
  intro p
  apply Prod.ext
  · funext l
    rcases read_main o hn l with h | ⟨i, hi, h⟩
    · rw [h, h]
    · rw [h]
      simp only [swapLayers, ite_eq_left hi]
  · funext i l
    by_cases h : l.dir = 2 ∧ l.site 2 = timeAt o i
    · change (if _ then (swapLayers o p).1 l else (swapLayers o p).2 i l) = _
      rw [ite_eq_left h]
      simp only [swapLayers, refresh, h.1, ↓reduceIte, h.2]
      exact congrFun ((distinct_times o hn).extend_apply p.2 (fun _ ↦ p.1) i) l
    · simp [swapLayers, h]

omit [NeZero L] [Fintype (LatticeLink 3 L)] in
private theorem swap_cont (hn : n ≤ L) : Continuous (swapLayers (n := n) o) := by
  change Continuous (fun p : Joint L n ↦ ((swapLayers o p).1, (swapLayers o p).2))
  apply Continuous.prodMk
  · apply continuous_pi
    intro l
    rcases read_main o hn l with h | ⟨i, _, h⟩ <;> simp_rw [h] <;> fun_prop
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro l
    simp only [swapLayers]
    split <;> fun_prop

private abbrev jointBase (L n : ℕ) [Fintype (LatticeLink 3 L)] :=
  (base L).prod (Measure.pi fun _ : Fin n ↦ base L)

omit [NeZero L] in
private theorem swap_integral (hn : n ≤ L) (g : Joint L n → ℝ) :
    (∫ p, g (swapLayers o p) ∂jointBase L n) = ∫ p, g p ∂jointBase L n := by
  let T : Joint L n →* Joint L n :=
    { toFun := swapLayers o
      map_one' := by
        apply Prod.ext
        · funext l
          rcases read_main o hn l with h | ⟨i, _, h⟩ <;> rw [h]
          rfl
        · funext i l
          simp [swapLayers]
      map_mul' := by
        intro p q
        apply Prod.ext
        · funext l
          change (swapLayers o (p * q)).1 l = (swapLayers o p).1 l * (swapLayers o q).1 l
          rcases read_main o hn l with h | ⟨i, _, h⟩ <;> simp only [h] <;> rfl
        · funext i l
          simp only [swapLayers, Prod.snd_mul, Prod.fst_mul, Pi.mul_apply]
          split <;> rfl }
  have : su2Haar.IsHaarMeasure := by unfold su2Haar; infer_instance
  have : (base L).IsHaarMeasure := by unfold base; infer_instance
  have : (Measure.pi fun _ : Fin n ↦ base L).IsHaarMeasure := by infer_instance
  have : (jointBase L n).IsHaarMeasure := by unfold jointBase; infer_instance
  have hp : MeasurePreserving T (jointBase L n) (jointBase L n) :=
    MonoidHom.measurePreserving (f := T) (swap_cont o hn) (swap_twice o hn).surjective rfl
  let e : Joint L n ≃ᵐ Joint L n :=
    ⟨⟨_, _, swap_twice o hn, swap_twice o hn⟩, (swap_cont o hn).measurable,
      (swap_cont o hn).measurable⟩
  exact hp.integral_comp e.measurableEmbedding g

end Swap

section Weights

omit [Fintype (LatticeLink 3 L)]

private def planeWeight (βh : ℝ) (x : FinLatticeSites 3 L) (H : Field L) : ℝ :=
  (-βh) * (2 - (plaquetteHolonomy (G := SU2) H ⟨x, 0, 1, by decide⟩).val.trace.re)

private theorem log_eq (βh βv : ℝ) (H : Field L) :
    -FiniteRarity.cost βh βv H =
      ∑ x, (planeWeight βh x H + starWeight βv x H H) := by
  have h : splice H H = H := by funext l; simp [splice]
  simp only [FiniteRarity.cost, ← Finset.sum_neg_distrib, neg_add, planeWeight,
    starWeight, h, neg_mul]

omit [NeZero L] in
private theorem star_congr (βv : ℝ) (x : FinLatticeSites 3 L) {H K z w : Field L}
    (hh : ∀ l : LatticeLink 3 L, l.dir ≠ 2 → H l = K l)
    (hz : ∀ y : FinLatticeSites 3 L, y 2 = x 2 → z ⟨y, 2⟩ = w ⟨y, 2⟩) :
    starWeight βv x H z = starWeight βv x K w := by
  have hv (a : Fin 3) (ha : a < 2) :
      plaquetteHolonomy (G := SU2) (splice H z) ⟨x, a, 2, ha⟩ =
      plaquetteHolonomy (G := SU2) (splice K w) ⟨x, a, 2, ha⟩ := by
    have he : siteShift 3 L x a 2 = x 2 := by simp [siteShift, ha.ne']
    simp [plaquetteHolonomy, LatticePlaquette.boundaryLinks, splice, ha.ne,
      hh ⟨x, a⟩ ha.ne, hh ⟨siteShift 3 L x 2, a⟩ ha.ne, hz x rfl, hz _ he]
  simp only [starWeight, hv]

variable (o : FinLatticeSites 3 L)

omit [NeZero L] in
private theorem horizontal (p : Joint L n) (l : LatticeLink 3 L) (h : l.dir ≠ 2) :
    (swapLayers o p).1 l = p.1 l := by simp [swapLayers, refresh, h]

private theorem layer_fixed (p : Joint L n) (βv : ℝ) (t : ZMod L) :
    layerWeight βv t (swapLayers o p).1 = layerWeight βv t p.1 := by
  funext z
  apply Finset.sum_congr rfl
  intro x _
  rw [star_congr βv x (horizontal o p) (z := z) (w := z) (fun _ _ ↦ rfl)]

private def energy (βh βv : ℝ) (p : Joint L n) :=
  -FiniteRarity.cost βh βv p.1 + ∑ i, layerWeight βv (timeAt o i) p.1 (p.2 i)

private theorem energy_fixed (hn : n ≤ L) (βh βv : ℝ) (p : Joint L n) :
    energy o βh βv (swapLayers o p) = energy o βh βv p := by
  simp only [energy, log_eq, layerWeight]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin n)),
    Finset.sum_comm (s := Finset.univ (α := Fin n)), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hp : planeWeight βh x (swapLayers o p).1 = planeWeight βh x p.1 := by
    simp [planeWeight, plaquetteHolonomy, LatticePlaquette.boundaryLinks, swapLayers, refresh]
  rw [hp]
  by_cases ht : ∃ i : Fin n, timeAt o i = x 2
  · obtain ⟨i, hi⟩ := ht
    have he (j : Fin n) : x 2 = timeAt o j ↔ i = j :=
      ⟨fun h ↦ distinct_times o hn (hi.trans h), fun h ↦ hi.symm.trans (congrArg (timeAt o) h)⟩
    simp only [he, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hz (y : FinLatticeSites 3 L) (hy : y 2 = x 2) :
        (swapLayers o p).1 ⟨y, 2⟩ = p.2 i ⟨y, 2⟩ := by
      simp only [swapLayers, refresh, ↓reduceIte, hy, ← hi]
      exact congrFun ((distinct_times o hn).extend_apply p.2 (fun _ ↦ p.1) i) _
    have hw (y : FinLatticeSites 3 L) (hy : y 2 = x 2) :
        (swapLayers o p).2 i ⟨y, 2⟩ = p.1 ⟨y, 2⟩ := by simp [swapLayers, hy, hi]
    rw [star_congr βv x (horizontal o p) hz, star_congr βv x (horizontal o p) hw]
    exact add_right_comm _ _ _
  · have he (j : Fin n) : x 2 ≠ timeAt o j := fun h ↦ ht ⟨j, h.symm⟩
    simp only [he, ↓reduceIte, Finset.sum_const_zero, add_zero]
    apply congrArg (planeWeight βh x p.1 + ·)
    apply star_congr βv x (horizontal o p)
    intro y hy
    simp only [swapLayers, refresh, ↓reduceIte, hy]
    exact congrFun (Function.extend_apply' p.2 (fun _ ↦ p.1) _ ht) _

end Weights

section Product

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

private theorem int_cons (ν : Fin (n + 1) → Measure X) [∀ j, IsProbabilityMeasure (ν j)]
    (f : (Fin (n + 1) → X) → ℝ) (hf : Continuous f) :
    (∫ z, f z ∂Measure.pi ν) =
      ∫ x, ∫ y : Fin n → X, f (Fin.cons x y) ∂Measure.pi (fun i ↦ ν i.succ) ∂ν 0 := by
  have he := (measurePreserving_piFinSuccAbove ν 0).symm
  have hi := hf.integrable_of_hasCompactSupport (μ := Measure.pi ν)
    (HasCompactSupport.of_compactSpace _)
  rw [← he.integral_comp', integral_prod _ (by exact he.integrable_comp_of_integrable hi)]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.insertNth_zero, Fin.zero_succAbove, cast_eq]

private theorem density_pi (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Fin n → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    (d : Fin n → X → ℝ) (hd : ∀ i, Continuous (d i))
    (hdν : ∀ i (g : X → ℝ), (∫ x, g x ∂ν i) = ∫ x, d i x * g x ∂μ)
    (f : (Fin n → X) → ℝ) (hf : Continuous f) :
    (∫ z, f z ∂Measure.pi ν) =
      ∫ z, (∏ i, d i (z i)) * f z ∂Measure.pi (fun _ ↦ μ) := by
  induction n with
  | zero =>
    have hc (z : Fin 0 → X) : f z = f Fin.elim0 := congrArg f (Subsingleton.elim _ _)
    simp [hc]
  | succ n ih =>
    rw [int_cons ν f hf, int_cons (fun _ ↦ μ) _ (by fun_prop), hdν]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ih (fun i ↦ ν i.succ) (fun i ↦ d i.succ) (fun i ↦ hd i.succ)
      (fun i ↦ hdν i.succ) (fun y ↦ f (Fin.cons x y))
      (hf.comp (continuous_const.finCons continuous_id)), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]

private theorem flatten_aux (μ : Measure X) [IsProbabilityMeasure μ]
    (S : X → ℝ) (ν : Fin n → X → Measure X) [∀ i x, IsProbabilityMeasure (ν i x)]
    (d : Fin n → X → X → ℝ) (hd : ∀ i x, Continuous (d i x))
    (hdν : ∀ i u (g : X → ℝ), (∫ x, g x ∂ν i u) = ∫ x, d i u x * g x ∂μ)
    (D : X × (Fin n → X) → ℝ) (hD : Continuous D)
    (he : ∀ u z, D (u, z) = (Real.exp (S u) / ∫ y, Real.exp (S y) ∂μ) * ∏ i, d i u (z i))
    (f : X × (Fin n → X) → ℝ) (hf : Continuous f) :
    (∫ H, ∫ z, f (H, z) ∂Measure.pi (fun i ↦ ν i H) ∂μ.tilted S) =
      ∫ p, D p * f p ∂μ.prod (Measure.pi fun _ ↦ μ) := by
  have hi := (hD.mul hf).integrable_of_hasCompactSupport
    (μ := μ.prod (Measure.pi fun _ : Fin n ↦ μ)) (HasCompactSupport.of_compactSpace _)
  rw [integral_tilted, integral_prod (fun p ↦ D p * f p) hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun H ↦ ?_)
  dsimp only
  rw [density_pi μ (fun i ↦ ν i H) (fun i ↦ d i H) (fun i ↦ hd i H)
    (fun i ↦ hdν i H) (fun z ↦ f (H, z)) (hf.comp (continuous_const.prodMk continuous_id)),
    smul_eq_mul, ← integral_const_mul]
  simp only [he, mul_assoc]

end Product

section Resampling

private def density (S : Field L → ℝ) (z : Field L) :=
  Real.exp (S z) / ∫ y, Real.exp (S y) ∂base L

private theorem cont_density (βv : ℝ) (t : ZMod L) :
    Continuous (fun p : Field L × Field L ↦ density (layerWeight βv t p.1) p.2) := by
  apply (Real.continuous_exp.comp (cont_layer βv t)).div
    ((partition_cont βv t).comp continuous_fst)
  intro p
  exact (integral_exp_pos ((Real.continuous_exp.comp (cont_layer βv t)).comp
    (continuous_const.prodMk continuous_id) |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).ne'

variable (o : FinLatticeSites 3 L) (βh βv : ℝ)

private def jointDensity (p : Joint L n) :=
  density (fun H ↦ -FiniteRarity.cost βh βv H) p.1 *
    ∏ i, density (layerWeight βv (timeAt o i) p.1) (p.2 i)

private theorem joint_cont : Continuous (jointDensity (n := n) o βh βv) := by
  have hch : Continuous FiniteRarity.chord :=
    ADW.QuaternionSU2Sphere.sphereHomeomorphSU2.symm.continuous.dist continuous_const
  have hc : Continuous (fun z : Field L ↦ -FiniteRarity.cost βh βv z) := by
    simp only [FiniteRarity.cost, FiniteRarity.trace_deficit, plaquetteHolonomy]
    fun_prop
  unfold jointDensity
  refine Continuous.mul (g := fun p : Joint L n ↦
    ∏ i, density (layerWeight βv (timeAt o i) p.1) (p.2 i)) ?_ ?_
  · exact ((Real.continuous_exp.comp hc).comp continuous_fst).div_const _
  · refine continuous_finsetProd (f := fun i (p : Joint L n) ↦
      density (layerWeight βv (timeAt o i) p.1) (p.2 i)) Finset.univ ?_
    intro i _
    have hc : Continuous (fun p : Joint L n ↦ (p.1, p.2 i)) := by fun_prop
    have h := (cont_density βv (timeAt o i)).comp hc
    simp only [Function.comp_def] at h
    exact h

private theorem density_fixed (hn : n ≤ L) (p : Joint L n) :
    jointDensity o βh βv (swapLayers o p) = jointDensity o βh βv p := by
  simp only [jointDensity, density, Finset.prod_div_distrib, div_mul_div_comm,
    ← Real.exp_sum, ← Real.exp_add]
  have h := energy_fixed o hn βh βv p
  unfold energy at h
  rw [h]
  simp only [layer_fixed]

private theorem flatten (f : Joint L n → ℝ) (hf : Continuous f) :
    (∫ H, ∫ z, f (H, z) ∂Measure.pi (fun i ↦ layerKernel βv (timeAt o i) H)
      ∂gaugeLaw L βh βv) =
      ∫ p, jointDensity o βh βv p * f p ∂jointBase L n := by
  refine flatten_aux (base L) (fun H ↦ -FiniteRarity.cost βh βv H)
    (fun i H ↦ layerKernel βv (timeAt o i) H)
    (fun i H ↦ density (layerWeight βv (timeAt o i) H)) ?_ ?_
    (jointDensity o βh βv) (joint_cont o βh βv) (fun _ _ ↦ rfl) f hf
  · intro i H
    have hc : Continuous (fun z : Field L ↦ (H, z)) := by fun_prop
    have h := (cont_density βv (timeAt o i)).comp hc
    simp only [Function.comp_def] at h
    exact h
  · intro i H g
    rw [layerKernel_apply, integral_tilted]
    rfl

/-- Exact resampling of any number of consecutive distinct layers under the
finite anisotropic Wilson law. The couplings are arbitrary real numbers. -/
theorem gaugeLaw_resamples (hn : n ≤ L) :
    Resamples (gaugeLaw L βh βv) o
      (fun i : Fin n ↦ layerKernel βv ((vertical o i.val (0, 0)).site 2)) := by
  intro f hf
  have h₁ := flatten o βh βv (fun p : Joint L n ↦ f p.1) (hf.comp continuous_fst)
  have h₂ := flatten o βh βv (fun p : Joint L n ↦ f (swapLayers o p).1)
    (hf.comp (continuous_fst.comp (swap_cont o hn)))
  simp only [integral_const, probReal_univ, one_smul] at h₁
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  rw [← swap_integral o hn (fun p ↦ jointDensity o βh βv p * f p.1)]
  simp only [density_fixed o βh βv hn]

end Resampling

end SKEFTHawking.LatticeGauge.CoarseWilson
