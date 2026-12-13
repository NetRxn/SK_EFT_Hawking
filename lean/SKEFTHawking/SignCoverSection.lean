import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Splitting a continuous sign cocycle

The signs form a discrete fibre. Gluing by an overlap cocycle therefore gives a covering.
A lift of the identity on a simply connected, locally path-connected base gives the desired
signs in every chart. Neither the patches nor their intersections need to be connected.
-/

namespace SKEFTHawking.SurfaceNormalOrientation

noncomputable section

variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  {ι : Type}

/-- Read the lift of the identity in each bundle chart. -/
private theorem discrete_chart_section {F : Type} [TopologicalSpace F] [DiscreteTopology F]
    (Z : FiberBundleCore ι X F) (v : F) :
    ∃ s : ι → X → F, (∀ i, ContinuousOn (s i) (Z.baseSet i)) ∧
      ∀ i j x, x ∈ Z.baseSet i → x ∈ Z.baseSet j → s j x = Z.coordChange i j x (s i x) := by
  obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := X)
  have hcov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap
  obtain ⟨f, ⟨_, hf⟩, _⟩ := hcov.existsUnique_continuousMap_lifts
    (ContinuousMap.id X) x₀ ⟨x₀, v⟩ rfl
  have hbase (x : X) : (f x).1 = x := congrFun hf x
  refine ⟨fun i x ↦ (Z.localTriv i (f x)).2, ?_, ?_⟩
  · intro i
    refine ((Z.localTriv i).continuousOn.comp f.continuous.continuousOn ?_).snd
    intro x hx
    change (f x).1 ∈ Z.baseSet i
    rwa [hbase]
  · intro i j x hi hj
    have hm : (f x).1 ∈ Z.baseSet (Z.indexAt (f x).1) ∩ Z.baseSet i ∩ Z.baseSet j :=
      ⟨⟨Z.mem_baseSet_at _, by rwa [hbase]⟩, by rwa [hbase]⟩
    calc
      _ = Z.coordChange i j (f x).1 (Z.localTriv i (f x)).2 :=
        (Z.coordChange_comp _ _ _ _ hm (f x).2).symm
      _ = _ := by rw [hbase]

private abbrev SignFiber := {z : ℂ // z = 1 ∨ z = -1}

/-- Extend sign multiplication to all inputs. Only values on overlaps are used. -/
private def signAction (a : ℂ) (v : SignFiber) : SignFiber := by
  classical
  exact if h : a = 1 ∨ a = -1 then
    ⟨a * v.val, by
      rcases h with h | h <;> rcases v.property with e | e <;> simp [h, e]⟩
  else v

private theorem signAction_val {a : ℂ} (h : a = 1 ∨ a = -1) (v : SignFiber) :
    (signAction a v).val = a * v.val := by
  simp [signAction, h]

/-- A sign cocycle on an open cover splits into continuous chart signs. -/
theorem sign_section (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (c : ι → ι → X → ℂ) (hcont : ∀ i j, ContinuousOn (c i j) (U i ∩ U j))
    (hs : ∀ i j x, x ∈ U i → x ∈ U j → c i j x = 1 ∨ c i j x = -1)
    (hm : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → c j k x * c i j x = c i k x) :
    ∃ s : ι → X → ℂ, (∀ i, ContinuousOn (s i) (U i)) ∧
      (∀ i x, x ∈ U i → s i x = 1 ∨ s i x = -1) ∧
      (∀ i j x, x ∈ U i → x ∈ U j → s j x = c i j x * s i x) := by
  letI : Finite SignFiber := (Set.finite_singleton (-1 : ℂ)).insert 1 |>.to_subtype
  let Z : FiberBundleCore ι X SignFiber := {
    baseSet := U
    isOpen_baseSet := ho
    indexAt := fun x ↦ (hc x).choose
    mem_baseSet_at := fun x ↦ (hc x).choose_spec
    coordChange := fun i j x ↦ signAction (c i j x)
    coordChange_self := by
      intro i x hx v
      have h := hs i i x hx hx
      have hsq : c i i x * c i i x = 1 := by rcases h with e | e <;> simp [e]
      have he := (hm i i i x hx hx hx).symm.trans hsq
      apply Subtype.ext
      rw [signAction_val h, he, one_mul]
    continuousOn_coordChange := by
      intro i j
      refine (Topology.IsInducing.subtypeVal (t := {z : ℂ | z = 1 ∨ z = -1})).continuousOn_iff.mpr ?_
      have h : ContinuousOn (fun p : X × SignFiber ↦ c i j p.1 * p.2.val)
          ((U i ∩ U j) ×ˢ Set.univ) :=
        ((hcont i j).comp continuous_fst.continuousOn (fun p (hp : p ∈ (U i ∩ U j) ×ˢ (Set.univ : Set SignFiber)) ↦ hp.1)).mul
          (continuous_subtype_val.comp continuous_snd).continuousOn
      exact h.congr fun p hp ↦ signAction_val (hs i j p.1 hp.1.1 hp.1.2) p.2
    coordChange_comp := by
      intro i j k x hx v
      obtain ⟨⟨hi, hj⟩, hk⟩ := hx
      apply Subtype.ext
      rw [signAction_val (hs j k x hj hk), signAction_val (hs i j x hi hj),
        signAction_val (hs i k x hi hk), ← mul_assoc, hm i j k x hi hj hk] }
  obtain ⟨s, hsc, hsm⟩ := discrete_chart_section Z ⟨1, Or.inl rfl⟩
  refine ⟨fun i x ↦ (s i x).val, fun i ↦ continuous_subtype_val.comp_continuousOn (hsc i),
    fun i x _ ↦ (s i x).property, ?_⟩
  intro i j x hi hj
  exact (congrArg Subtype.val (hsm i j x hi hj)).trans (signAction_val (hs i j x hi hj) (s i x))

end

end SKEFTHawking.SurfaceNormalOrientation
