import SKEFTHawking.Spin4VectorGenerators

/-!
# A second rotating copy of the coframe vector

In the off-diagonal Hermitian carrier the complex multiples of the real
quaternion block co-rotate. Matching the second copy to the paired axes
preserves the exterior visible sector. The central signs and the existence
of the first vector copy alone therefore cannot force the missing line.
The axis identification and exterior action here describe a specific
alternative. No physical choice of this carrier is asserted.
-/

namespace SKEFTHawking.ADW.Spin4VectorCarrier
open Spin10.Exterior FiniteGrassmannCoframe
noncomputable section

def copyAxes (b : Bool) : Fin 4 ↪ Axis :=
  ⟨fun j ↦ (j.castSucc,b), fun _ _ h ↦ Fin.castSucc_injective _ (congrArg Prod.fst h)⟩

private theorem copyAxes_apply (b : Bool) (i : Fin 4) : copyAxes b i = (i.castSucc, b) := rfl

def doubled (r : Turn) (a : ℝ) : Matrix Axis Axis ℝ :=
  generator (copyAxes false) r + a • generator (copyAxes true) r

/-- On either copy the columns are precisely derivatives of the source
orbit. Cross terms vanish and the fifth mode is fixed. -/
theorem doubled_entry (r : Turn) (i j : Fin 4) (b c : Bool) :
    doubled r 1 (copyAxes b i) (copyAxes c j) =
      if b = c then deriv (orbit r (Pi.single j 1)) 0 i else 0 := by
  cases b <;> cases c <;>
    simp [doubled,generator,copyAxes_apply,Matrix.sum_apply,Matrix.single_apply,ite_and]

theorem doubled_padding (r : Turn) (b : Bool) (x : Axis) :
    doubled r 1 (Fin.last 4,b) x = 0 ∧ doubled r 1 x (Fin.last 4,b) = 0 := by
  have hn (i : Fin 4) : i.castSucc ≠ (4 : Fin 5) := by fin_cases i <;> decide
  simp [doubled,generator,copyAxes_apply,Matrix.sum_apply,hn]

theorem doubled_skew (r : Turn) (a : ℝ) (x y : Axis) :
    doubled r a x y = -doubled r a y x := by
  simp only [doubled,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [generator_skew _ _ x y,generator_skew (copyAxes true) _ x y]
  ring

theorem doubled_commutes (r : Turn) : Commute (doubled r 1) polarization := by
  apply (commutes_iff_anomalous_zero (doubled_skew r 1)).mpr
  intro i j _
  rw [anomalous_zero_iff]
  cases r <;> simp [doubled,generator_leftI,generator_rightI,generator_leftJ,generator_rightJ,
    planeRotation,Matrix.single_apply,copyAxes_apply]

theorem left_commutes_iff (a : ℝ) :
    Commute (doubled .leftI a) polarization ↔ a = 1 := by
  constructor
  · intro h
    have he := ((anomalous_zero_iff _ _ _).mp
      ((commutes_iff_anomalous_zero (doubled_skew .leftI a)).mp h 0 1 (by decide))).1
    simp +decide [doubled,generator_leftI,planeRotation,copyAxes_apply] at he
    simpa [eq_comm] using he
  · rintro rfl; exact doubled_commutes _

theorem doubled_visible (r : Turn) (v : State) (hv : v ∈ visible) :
    spinGenerator (doubled r 1) v ∈ visible := by
  have h := (visible_spin_iff_of_invariant (doubled_skew r 1)
    (T := 0) (by simp)).mpr (doubled_commutes r) v hv
  simpa using h

theorem visible_witness : visible ≠ ⊤ ∧
    ∀ r : Turn, ∀ v ∈ visible, spinGenerator (doubled r 1) v ∈ visible := by
  refine ⟨?_, doubled_visible⟩
  intro h
  exact vacuum_not_visible (by rw [h];trivial)

theorem full_of_mismatch {a : ℝ} (ha : a ≠ 1) {W : Submodule ℂ State}
    (hw : visible ≤ W) {T : Module.End ℂ State} (hT : ∀ v ∈ visible, T v ∈ visible)
    (stable : ∀ v ∈ W, (T + spinGenerator (doubled .leftI a)) v ∈ W) :
    W = ⊤ :=
  top_of_skew_mixing_of_invariant hw (doubled_skew .leftI a)
    (mt (left_commutes_iff a).mp ha) hT stable

open QuaternionSU2Sphere FiniteDiracQuaternionSpecialization

def pairBlock (u : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : Block :=
  sourceBlock u.1 + Complex.I • sourceBlock u.2

theorem pairBlock_basis (i : Fin 4) :
    offDiagonal (pairBlock (Pi.single i 1,0)) = gamma (i + 3) := by
  have hz : sourceBlock 0 = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [sourceBlock,changeSigns,quaternionBlock]
  simp [pairBlock,sourceBlock_basis,hz,offDiagonal_q]

theorem pairBlock_injective : Function.Injective pairBlock := by
  intro x y h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp only [Complex.ext_iff] at h00 h01 h10 h11
  simp [pairBlock,sourceBlock,changeSigns,quaternionBlock] at h00 h01 h10 h11
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp <;> linarith

theorem sourceBlock_coaction (r : Turn) (x y : Fin 4 → ℝ) (t : ℝ) :
    vectorAction (curve r t) (sourceBlock x + Complex.I • sourceBlock y) =
      sourceBlock (orbit r x t) + Complex.I • sourceBlock (orbit r y t) := by
  rw [sourceBlock_orbit,sourceBlock_orbit]
  simp [vectorAction,Matrix.mul_add,Matrix.add_mul]
open scoped Matrix in
theorem dirac_coaction (r : Turn) (x y : Fin 4 → ℝ) (t : ℝ) :
    dirac (curve r t) * offDiagonal (pairBlock (x,y)) * (dirac (curve r t))ᴴ =
      offDiagonal (pairBlock (orbit r x t,orbit r y t)) := by
  rw [dirac_conjugation_offDiagonal]
  exact congrArg offDiagonal (sourceBlock_coaction r x y t)

theorem paired_velocity (r : Turn) (x y : Fin 4 → ℝ) :
    HasDerivAt (fun t ↦ (orbit r x t,orbit r y t)) (velocity r x,velocity r y) 0 :=
  (orbit_deriv r x).prodMk (orbit_deriv r y)

end
end SKEFTHawking.ADW.Spin4VectorCarrier
