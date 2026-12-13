import SKEFTHawking.PinPlusSpinorRestriction

/-!
# Directional derivatives of the ambient polynomial spinors

A real parameter may vary all five complex coordinates. Differentiation along such
paths recovers the formal first jet, including at zeros of individual coordinates.
Multiplication by the Clifford symbol realizes the radial jet by the product rule.
-/

namespace SKEFTHawking.PinPlusSpinorDerivatives

open PinPlusSpinorTower PinPlusSpinorRestriction

noncomputable section

/-- Contract a formal first jet with a velocity vector. -/
def direction (j : Jet) (v : ℂ × (Fin 4 → ℂ)) : Spinor :=
  v.1 • j.dt + ∑ i, v.2 i • j.dx i

private def dropOne (s : Multiset (Fin 4)) (x : Fin 4 → ℂ) (i : Fin 4) : ℂ :=
  (s.count i : ℂ) * ((s.erase i).map x).prod

private theorem dropOne_cons (a : Fin 4) (s : Multiset (Fin 4)) (x : Fin 4 → ℂ) (i : Fin 4) :
    dropOne (a ::ₘ s) x i =
      (if i = a then (s.map x).prod else 0) + x a * dropOne s x i := by
  unfold dropOne
  by_cases he : a = i
  · subst i
    simp only [Multiset.count_cons_self, Multiset.erase_cons_head, Nat.cast_add,
      Nat.cast_one, if_true]
    by_cases ha : a ∈ s
    · rw [← mul_assoc, mul_comm (x a), mul_assoc, Multiset.prod_map_erase ha]
      ring
    · simp [Multiset.count_eq_zero_of_notMem ha]
  · simp [Ne.symm he, Multiset.erase_cons_tail s he]
    ring

private theorem product_deriv {x : ℝ → Fin 4 → ℂ} {w : Fin 4 → ℂ}
    (h : HasDerivAt x w 0) (s : Multiset (Fin 4)) :
    HasDerivAt (fun t ↦ (s.map (x t)).prod) (∑ i, w i * dropOne s (x 0) i) 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [dropOne, hasDerivAt_const]
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, dropOne_cons, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, mul_left_comm (w _) (x 0 a), ← Finset.mul_sum]
    exact (hasDerivAt_pi.mp h a).mul ih

variable {z : ℝ → ℂ × (Fin 4 → ℂ)} {v : ℂ × (Fin 4 → ℂ)}

private theorem normal_path (h : HasDerivAt z v 0) :
    HasDerivAt (fun t ↦ (z t).1) v.1 0 := by
  simpa using h.hasFDerivAt.fst.hasDerivAt

private theorem spatial_path (h : HasDerivAt z v 0) :
    HasDerivAt (fun t ↦ (z t).2) v.2 0 := by
  simpa using h.hasFDerivAt.snd.hasDerivAt

private def dNormal (p v : ℂ × (Fin 4 → ℂ)) (k m : ℕ) (d : Data m) : Spinor :=
  ∑ s : Sym (Fin 4) m, ((k : ℂ) * p.1 ^ (k - 1) * v.1 *
    ((s : Multiset (Fin 4)).map p.2).prod) • d s

private def dSpatial (p v : ℂ × (Fin 4 → ℂ)) (k m : ℕ) (d : Data m) : Spinor :=
  ∑ s : Sym (Fin 4) m, (p.1 ^ k *
    ∑ i, v.2 i * dropOne (s : Multiset (Fin 4)) p.2 i) • d s

private theorem layer_deriv (h : HasDerivAt z v 0) (k m : ℕ) (d : Data m) :
    HasDerivAt (fun t ↦ ∑ s : Sym (Fin 4) m,
      ((z t).1 ^ k * ((s : Multiset (Fin 4)).map (z t).2).prod) • d s)
      (dNormal (z 0) v k m d + dSpatial (z 0) v k m d) 0 := by
  unfold dNormal dSpatial
  rw [← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun s _ ↦ ?_
  rw [← add_smul]
  exact (((normal_path h).pow k).mul (product_deriv (spatial_path h) s)).smul_const (d s)

variable (p : ℂ × (Fin 4 → ℂ))

private theorem erase_index (k m : ℕ) (d : Data (m+1)) (i : Fin 4) :
    (∑ s : Sym (Fin 4) (m+1),
      (p.1 ^ k * (v.2 i * dropOne (s : Multiset (Fin 4)) p.2 i)) • d s) =
    v.2 i • ∑ s : Sym (Fin 4) m, (p.1 ^ k * ((s : Multiset (Fin 4)).map p.2).prod) •
      ((s : Multiset (Fin 4)).count i + 1 : ℂ) • d (s.cons i) := by
  rw [← Finset.sum_filter_of_ne (p := fun s ↦ i ∈ s), Finset.smul_sum]
  · symm
    refine Finset.sum_bij (fun s _ ↦ s.cons i) (by simp) ?_ ?_ ?_
    · intro s _ t _ h
      exact (Sym.cons_inj_right i s t).mp h
    · intro s h
      have hi := (Finset.mem_filter.mp h).2
      exact ⟨s.erase i hi, Finset.mem_univ _, Sym.cons_erase hi⟩
    · intro s _
      simp only [dropOne, Sym.coe_cons, Multiset.count_cons_self, Multiset.erase_cons_head,
        Nat.cast_add, Nat.cast_one, smul_smul]
      congr 1
      ring
  · intro s _ h
    by_contra hi
    exact h (by simp [dropOne, Multiset.count_eq_zero_of_notMem
      (show i ∉ (s : Multiset (Fin 4)) from hi)])

private theorem successor_spatial (k m : ℕ) (d : Data (m+1)) :
    dSpatial p v k (m+1) d =
      ∑ i, v.2 i • ∑ s : Sym (Fin 4) m, (p.1 ^ k * ((s : Multiset (Fin 4)).map p.2).prod) •
        ((s : Multiset (Fin 4)).count i + 1 : ℂ) • d (s.cons i) := by
  simp only [dSpatial, Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ erase_index p k m d i

private theorem zero_spatial (k : ℕ) (d : Data 0) : dSpatial p v k 0 d = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  rw [Sym.eq_nil_of_card_zero s]
  simp [dropOne]

private def combine (n : ℕ) (u : Layers n) (f : ℕ → (m : ℕ) → Data m → Spinor) : Spinor :=
  ∑ k : Fin (n + 1), f k.val (n - k.val)
    (u k.val (n - k.val) ⟨Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)⟩)

private theorem align (n : ℕ) (u : Layers n) (f : ℕ → (m : ℕ) → Data m → Spinor)
    (k m r : ℕ) (h : k + m = n) (g : k + r = n) :
    f k m (u k m ⟨h⟩) = f k r (u k r ⟨g⟩) := by
  have : m = r := by omega
  subst r
  rfl

private theorem normal_eq (n : ℕ) (u : Layers n) :
    combine n u (dNormal p v) = v.1 • (polynomialJet p n u).dt := by
  cases n with
  | zero => simp [combine, dNormal, polynomialJet]
  | succ n =>
    unfold combine
    rw [Fin.sum_univ_succ (n := n + 1)]
    have hz (m : ℕ) (d : Data m) : dNormal p v 0 m d = 0 := by simp [dNormal]
    simp only [Fin.val_zero, hz, zero_add, Fin.val_succ, polynomialJet, eval, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine (align (n+1) u (dNormal p v) (k.val+1) _ (n-k.val) _ (by omega)).trans ?_
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change _ = v.1 • (p.1 ^ k.val * ((s : Multiset (Fin 4)).map p.2).prod) •
      (k.val + 1 : ℂ) • u (k.val+1) (n-k.val) ⟨by omega⟩ s
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, smul_smul]
    congr 1
    ring

private theorem spatial_eq (n : ℕ) (u : Layers n) :
    combine n u (dSpatial p v) = ∑ i, v.2 i • (polynomialJet p n u).dx i := by
  cases n with
  | zero => simp [combine, zero_spatial, polynomialJet]
  | succ n =>
    unfold combine
    rw [Fin.sum_univ_castSucc (n := n + 1)]
    have hz (m : ℕ) (d : Data m) (hm : m = 0) : dSpatial p v (n+1) m d = 0 := by
      subst m
      exact zero_spatial _ _ _
    simp only [Fin.val_last, Fin.val_castSucc, polynomialJet, eval]
    rw [hz _ _ (Nat.sub_self _), add_zero]
    conv_rhs =>
      enter [2, i]
      rw [Finset.smul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine (align (n+1) u (dSpatial p v) k.val _ (n-k.val+1) _ (by omega)).trans ?_
    exact successor_spatial p k.val (n-k.val) _

/-- The formal jet of every homogeneous coefficient array computes its derivative
along any differentiable path of complex coordinates with real parameter. -/
theorem eval_deriv (n : ℕ) (u : Layers n) (h : HasDerivAt z v 0) :
    HasDerivAt (fun t ↦ eval n u (z t).1 (z t).2) (direction (polynomialJet (z 0) n u) v) 0 := by
  unfold direction
  rw [← normal_eq, ← spatial_eq]
  unfold eval combine
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ ↦ layer_deriv h _ _ _

theorem direction_radial (j : Jet) :
    direction (j.radial p) v = clifford v j.value + clifford p (direction j v) := by
  simp only [direction, Jet.radial, smul_add, Finset.sum_add_distrib, map_add, map_sum, map_smul]
  rw [clifford_decompose v]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearEquiv.coe_coe]
  abel

/-- Differentiating the coordinate Clifford multiple includes the derivative of the
symbol itself. This gives precisely the contraction of the radial jet. -/
theorem radial_deriv (n : ℕ) (u : Layers n) (h : HasDerivAt z v 0) :
    HasDerivAt (fun t ↦ clifford (z t) (eval n u (z t).1 (z t).2))
      (direction ((polynomialJet (z 0) n u).radial (z 0)) v) 0 := by
  rw [direction_radial, polynomialJet_value]
  let B := (clifford.restrictScalars₁₂ ℝ ℝ).toContinuousBilinearMap
  exact (B.hasFDerivAt.comp_hasDerivAt 0 h).clm_apply (eval_deriv n u h)

end
end SKEFTHawking.PinPlusSpinorDerivatives
