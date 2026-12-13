import SKEFTHawking.PinPlusSymbolLifts

/-!
# Recovering symbol compatibility from the two lowest modes

On the polynomial tower, the constant fields force a commuting antipodal action to
use the same matrix everywhere. Their radial partners then force this matrix to commute
with all products of two unit Clifford vectors. The resulting scalar classification
does not require the action to square to one. That condition enters the order theorem.
The identification with an intrinsic Dirac operator remains a separate question.
-/

namespace SKEFTHawking.PinPlusSymbol
open PinPlusSpinorRestriction PinPlusSpinorTower PinPlusAngularOperator
open PinPlusSpectralRealization Module.End
noncomputable section

/-- Every fibre vector occurs as a constant field of frequency `-2`. -/
theorem constant_mode (v : Spinor) :
    ∃ u : solutions diracMatrices 0, ∀ p, mode (false, 0) u p = v := by
  let u : solutions diracMatrices 0 := ⟨fun _ _ _ _ ↦ v, by intro k m h; omega⟩
  refine ⟨u, fun p ↦ ?_⟩
  have hs (s : Sym (Fin 4) 0) : (s : Multiset (Fin 4)) = 0 :=
    Multiset.card_eq_zero.mp s.property
  simp [mode, sphereRestriction, PinPlusSpinorTower.eval, u, hs]

private theorem constant_values (u : solutions diracMatrices 0) (p q : UnitSphere) :
    mode (false, 0) u p = mode (false, 0) u q :=
  ground_rigid (embed (false, 0) u) (Subtype.ext (angular_mode (false, 0) u)) p q

variable (A : UnitSphere → Module.End ℂ Spinor) (U : Module.End ℂ tower)
    (hu : ∀ (f : tower) p, (U f).val p = A p (f.val (antipode p)))
    (hc : Commute operator U)

include hu hc in
private theorem preserve_mode (i : Bool × ℕ) (u : solutions diracMatrices i.2) :
    ∃ w : solutions diracMatrices i.2, ∀ p, A p (mode i u (antipode p)) = mode i w p := by
  let f := embed i u
  have he : operator f = frequency i • f := Subtype.ext (angular_mode i u)
  have hg : operator (U f) = frequency i • U f := by
    rw [← Module.End.mul_apply, hc.eq, Module.End.mul_apply, he, map_smul]
  have hr : (U f).val ∈ LinearMap.range (mode i) := by
    rw [← eigenspace_eq operator implements]
    exact ⟨U f, mem_eigenspace_iff.mpr hg, rfl⟩
  obtain ⟨w, hw⟩ := hr
  exact ⟨w, fun p ↦ (hu f p).symm.trans (congrFun hw.symm p)⟩

include hu hc in
theorem constant_action (p q : UnitSphere) (v : Spinor) : A p v = A q v := by
  obtain ⟨u, hv⟩ := constant_mode v
  obtain ⟨w, hw⟩ := preserve_mode A U hu hc (false, 0) u
  simp_rw [hv] at hw
  rw [hw, hw, constant_values w p q]

include hu hc in
/-- A single spinor gives the radial output at every point. The odd antipodal sign
is absorbed into that spinor. -/
theorem radial_action (v : Spinor) :
    ∃ w : Spinor, ∀ p, A p (clifford (coords p) v) = clifford (coords p) w := by
  obtain ⟨u, hv⟩ := constant_mode v
  obtain ⟨w, hw⟩ := preserve_mode A U hu hc (true, 0) u
  let n : UnitSphere := ⟨(1, 0), by simp⟩
  refine ⟨-mode (false, 0) w n, fun p ↦ ?_⟩
  have h := hw p
  change A p (radialRestriction diracMatrices 0 u (antipode p)) =
    radialRestriction diracMatrices 0 w p at h
  rw [radialRestriction_antipode, Nat.zero_add, pow_one, neg_one_smul, map_neg] at h
  change -A p (clifford (coords p) (mode (false, 0) u p)) =
    clifford (coords p) (mode (false, 0) w p) at h
  rw [hv, constant_values w p n] at h
  rw [map_neg, ← h, neg_neg]

include hu hc in
/-- Evaluating the same radial output at two points eliminates its unknown spinor. -/
theorem commute_pair (p q : UnitSphere) (v : Spinor) :
    A p (clifford (coords p) (clifford (coords q) v)) =
      clifford (coords p) (clifford (coords q) (A p v)) := by
  obtain ⟨w, hw⟩ := radial_action A U hu hc (clifford (coords q) v)
  have h := hw q
  rw [clifford_involutive q, constant_action A U hu hc q p] at h
  rw [hw, h, clifford_involutive q]

include hu hc in
/-- Complex linearity and commutation on the polynomial tower force one global scalar. -/
theorem scalar_of_operator : ∃ c : ℂ, ∀ p v, A p v = c • v := by
  let n : UnitSphere := ⟨(1, 0), by simp⟩
  have hC (i : Fin 4) (v : Spinor) : A n (C i v) = C i (A n v) := by
    let q : UnitSphere := ⟨(0, Pi.single i 1), by simp [Pi.single_apply]⟩
    have hn : coords n = (1, 0) := by ext <;> simp [coords, n]
    have hq : coords q = (0, Pi.single i 1) := by
      ext <;> simp [coords, q, Pi.single_apply]
      split <;> simp
    have h := commute_pair A U hu hc n q v
    rw [hn, hq] at h
    exact h
  obtain ⟨c, h⟩ := commutant (A n) hC
  exact ⟨c, fun p v ↦ (constant_action A U hu hc p n v).trans (h v)⟩

include hu hc in
/-- Symbol compatibility follows from commutation alone for this antipodal action. -/
theorem symbol_of_operator (p : UnitSphere) (w : R5) (v : Spinor) :
    A p (symbol (antipode p) (-w) v) = symbol p w (A p v) := by
  obtain ⟨c, h⟩ := scalar_of_operator A U hu hc
  rw [deck_symbol, h, h, symbol, symbol, map_smul, map_smul]

include hu hc in
/-- Both involutive lifts have Abel phase of order sixteen on the algebraic tower.
No separate symbol compatibility hypothesis is needed. -/
theorem order_of_commuting_lift (hd : ∀ p v, A (antipode p) (A p v) = v) :
    orderOf (response A) = 16 :=
  order_of_lift A (symbol_of_operator A U hu hc) hd U hu hc

end
end SKEFTHawking.PinPlusSymbol
