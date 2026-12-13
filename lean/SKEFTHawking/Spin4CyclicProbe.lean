import SKEFTHawking.Spin4CurvatureProbes

/-!
# A cyclicity test for the even exterior commutant

If a single polynomial in the four operators has a cyclic vector, all
endomorphisms commuting with those operators commute with each other.
Here the concrete test uses sixteen consecutive powers. The span hypothesis
is explicit. Neither cyclicity nor a physical interpretation is assumed as
a theorem of this module.
-/

namespace SKEFTHawking.ADW.Spin4VectorCarrier
noncomputable section
open Spin10.Exterior

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem cyclic_commute (P X Y : Module.End ℂ V) (v : V)
    (h : Submodule.span ℂ (Set.range (fun n : ℕ ↦ (P ^ n) v)) = ⊤)
    (hx : Commute X P) (hy : Commute Y P) : Commute X Y := by
  have ext (A B : Module.End ℂ V) (ha : Commute A P) (hb : Commute B P)
      (he : A v = B v) : A = B := by
    apply LinearMap.ext
    intro w
    have hw : w ∈ Submodule.span ℂ (Set.range (fun n : ℕ ↦ (P ^ n) v)) := h.symm ▸
      Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨n,rfl⟩ := hw
      change (A * P ^ n) v = (B * P ^ n) v
      rw [(ha.pow_right n).eq, (hb.pow_right n).eq, Module.End.mul_apply,
        Module.End.mul_apply, he]
    | zero => simp
    | add _ _ _ _ h k => rw [map_add, map_add, h, k]
    | smul _ _ _ h => rw [map_smul, map_smul, h]
  have hpoly : ∃ A : Module.End ℂ V, A v = X v ∧ Commute A P ∧ Commute A Y := by
    suffices hh : ∀ w ∈ Submodule.span ℂ (Set.range (fun n : ℕ ↦ (P ^ n) v)),
        ∃ A : Module.End ℂ V, A v = w ∧ Commute A P ∧ Commute A Y by
      apply hh
      rw [h]; exact Submodule.mem_top
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨n,rfl⟩ := hw
      exact ⟨_,rfl,(Commute.refl P).pow_left n,hy.symm.pow_left n⟩
    | zero => exact ⟨0, rfl, Commute.zero_left _, Commute.zero_left _⟩
    | add _ _ _ _ h k =>
      obtain ⟨A,rfl,ha,ha'⟩ := h
      obtain ⟨B,rfl,hb,hb'⟩ := k
      exact ⟨A+B,rfl,ha.add_left hb,ha'.add_left hb'⟩
    | smul c _ _ h =>
      obtain ⟨A,rfl,ha,ha'⟩ := h
      exact ⟨c • A,rfl,ha.smul_left c,ha'.smul_left c⟩
  obtain ⟨A,ha,hp,hc⟩ := hpoly
  rwa [ext A X hp hx ha] at hc

def sourceSpin (π : AxisOrder) (r : Turn) : Module.End ℂ State :=
  spinGenerator (combinedGenerator (vectorAxes π) (adjointRotation π) r)

/-- The quadratic terms test degeneracies left by linear combinations. -/
def spinProbe (π : AxisOrder) : Module.End ℂ State :=
  sourceSpin π .leftI + (3 : ℂ) • sourceSpin π .rightI +
    sourceSpin π .leftJ ^ 2 + (2 : ℂ) • (sourceSpin π .rightJ ^ 2)

theorem spinProbe_commutes (π : AxisOrder) {X : Module.End ℂ State}
    (hx : ∀ r, Commute X (sourceSpin π r)) : Commute X (spinProbe π) :=
  (((hx .leftI).add_right ((hx .rightI).smul_right _)).add_right
    ((hx .leftJ).pow_right 2)).add_right (((hx .rightJ).pow_right 2).smul_right _)

theorem spin_commutant_of_krylov (π : AxisOrder) (v : State)
    (h : Submodule.span ℂ (Set.range (fun i : Fin 16 ↦ (spinProbe π ^ i.val) v)) = ⊤)
    (X Y : Module.End ℂ State) (hx : ∀ r, Commute X (sourceSpin π r))
    (hy : ∀ r, Commute Y (sourceSpin π r)) : Commute X Y := by
  apply cyclic_commute (spinProbe π) X Y v _ (spinProbe_commutes π hx) (spinProbe_commutes π hy)
  apply top_unique
  rw [← h]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.val,rfl⟩

end
end SKEFTHawking.ADW.Spin4VectorCarrier
