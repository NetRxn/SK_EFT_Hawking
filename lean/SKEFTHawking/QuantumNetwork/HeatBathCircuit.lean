import SKEFTHawking.QuantumNetwork.IsingCircuitDepth
import SKEFTHawking.MarkovSemigroups.Dobrushin.Sweep
import SKEFTHawking.MarkovSemigroups.Dobrushin.FiniteDependence

/-!
# A heat-bath sweep is a shallow circuit

`IsingCircuitDepth` proves that above the critical value the symmetric Ising state needs a local
circuit of depth proportional to the side of the cube. This file gives the other side: in the window
`d tanh (2 β) < 1` of Dobrushin's condition the same state is prepared by a local circuit whose
depth is logarithmic in the side.

* `kernelLayer`, `kernelLayer_action`: a product of stochastic maps on the blocks is a layer of
  Kraus channels. It takes every state to the diagonal state of the new law.
* `HeatBath`, `HeatBath.colourLayer`: if the stars of the sites of one colour are disjoint, updating
  these sites at the same time is one layer whose blocks lie in the stars, and it equals the
  successive updates (`HeatBath.sum_layerProb_mul`).
* `isStarColouring_latticeColour`: on `ℤᵈ` the colour `∑ i, i xᵢ` modulo `2 d + 1` has this
  property. So one sweep has depth `2 d + 1`, blocks of at most `2 d + 1` wires and range `2`.
* `HeatBath.abs_mean_sweeps_sub_le`: if the rows of the influence matrix sum to at most `α`, then
  `k` sweeps from any state bring the mean of a function with oscillations `c` to within
  `α ^ k ∑ c` of its mean under the invariant law.
* `exists_circuit_boxLaw`: the finite-volume Ising law with any spins outside the cube.
* `exists_circuit_symState`, `ising_depth_high_low`: the symmetric infinite-volume state in the
  cube, which is also the target of the lower bound.

## Scope

The two targets differ. `exists_circuit_boxLaw` uses only the wires of the cube and treats one fixed
boundary condition. `exists_circuit_symState` uses further wires around the cube as ancillas. Their
number is finite but not estimated, because the proof uses the convergence of the finite-volume laws
without a rate. For `c = d tanh (2 β) < 1` the infinite-volume state is unique, so the symmetric
state is the only one. The mixture `IsingCircuitDepth.boxSymState` of the finite-volume laws with
plus and with minus spins outside is not treated at high temperature. Free and periodic boundary
conditions are not treated. Nothing is claimed for `β` between the window and the critical value.

The contraction is that of Dobrushin's uniqueness theorem (R. L. Dobrushin, Theory Probab. Appl. 13
(1968) 197). For rapid mixing at high temperature see R. L. Dobrushin and S. B. Shlosman, in
*Statistical Physics and Dynamical Systems* (1985) 347, and M. Aizenman and R. Holley, in
*Percolation Theory and Ergodic Theory of Infinite Particle Systems* (1987) 1. For phases of mixed
states defined by local channels see M. B. Hastings, Phys. Rev. Lett. 107 (2011) 210501, and
A. Coser and D. Pérez-García, Quantum 3 (2019) 174. No novelty is claimed.
-/

noncomputable section

open scoped BigOperators ComplexOrder
open Matrix

namespace SKEFTHawking.QuantumNetwork.HeatBathCircuit

open FiniteLocalChannelLayer ShallowCircuitOrder

section Star

variable {V κ : Type*}

/-- A colouring in which two sites of the same colour have no common neighbour and are not
neighbours: the stars of the sites of one colour are disjoint. -/
def IsStarColouring (G : SimpleGraph V) (col : V → κ) : Prop :=
  ∀ x y z, col x = col y → (x = z ∨ G.Adj x z) → (y = z ∨ G.Adj y z) → x = y

open Classical in
/-- The centre of the star of colour `a` that contains `w`, and `w` itself, marked as uncovered, if
there is none. -/
def centre (G : SimpleGraph V) (col : V → κ) (a : κ) (w : V) : V ⊕ V :=
  if h : ∃ x, col x = a ∧ (x = w ∨ G.Adj x w) then Sum.inl h.choose else Sum.inr w

private theorem centre_eq {G : SimpleGraph V} {col : V → κ} (hcol : IsStarColouring G col) {v w : V}
    (h : v = w ∨ G.Adj v w) : centre G col (col v) w = Sum.inl v := by
  have he : ∃ x, col x = col v ∧ (x = w ∨ G.Adj x w) := ⟨v, rfl, h⟩
  rw [centre, dite_eq_left he]
  exact congrArg _ (hcol _ _ w he.choose_spec.1 he.choose_spec.2 h)

end Star

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Layers of classical stochastic maps -/

section Kernel

variable {B : ℕ}

/-- A configuration of one block, continued by `false` to all wires. -/
def extendBlock (block : V → Fin B) {j : Fin B} (x : {w // block w = j} → Bool) (v : V) : Bool :=
  if h : block v = j then x ⟨v, h⟩ else false

/-- The configurations of all wires, twice, are families of pairs of block configurations. -/
private def pairSplit (block : V → Fin B) : (V → Bool) × (V → Bool) ≃
    ∀ j, ({w // block w = j} → Bool) × ({w // block w = j} → Bool) where
  toFun r j := (fun w ↦ r.1 w.1, fun w ↦ r.2 w.1)
  invFun s := (fun v ↦ (s (block v)).1 ⟨v, rfl⟩, fun v ↦ (s (block v)).2 ⟨v, rfl⟩)
  left_inv _ := rfl
  right_inv s := by
    funext j
    refine Prod.ext (funext ?_) (funext ?_) <;>
    · rintro ⟨w, hw⟩
      subst hw
      rfl

private theorem sqrt_mul_sqrt {a : ℝ} (ha : 0 ≤ a) : (√a : ℂ) * (√a : ℂ) = a := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha]

private theorem sum_prod_eq_one {W : Type*} [Fintype W] [DecidableEq W] {q : W → Bool → ℝ}
    (h1 : ∀ w, q w true + q w false = 1) : ∑ y : W → Bool, ∏ w, q w (y w) = 1 := by
  rw [← Fintype.prod_sum fun w b ↦ q w b]
  exact Finset.prod_eq_one fun w _ ↦ by rw [Fintype.sum_bool, h1]

/-- **A layer of classical stochastic maps.** Every wire `v` of a block draws a new value `b` with
probability `q v x b`, independently of the other wires, where `x` is the old configuration of the
block, continued by `false`. The block is measured in the computational basis and the new basis
state is prepared. -/
def kernelLayer (block : V → Fin B) (q : V → (V → Bool) → Bool → ℝ) (h0 : ∀ v x b, 0 ≤ q v x b)
    (h1 : ∀ v x, q v x true + q v x false = 1) : WireLayer V Bool where
  blocks := B
  blockOf := block
  count j := Fintype.card (({w // block w = j} → Bool) × ({w // block w = j} → Bool))
  operator j a := Matrix.single ((Fintype.equivFin _).symm a).1 ((Fintype.equivFin _).symm a).2
    (√(∏ w : {w // block w = j}, q w.1 (extendBlock block ((Fintype.equivFin _).symm a).2)
      (((Fintype.equivFin _).symm a).1 w)) : ℂ)
  normalized j := by
    let T := {w // block w = j}
    let P (r : (T → Bool) × (T → Bool)) : ℝ := ∏ w : T, q w.1 (extendBlock block r.2) (r.1 w)
    have hP (r) : 0 ≤ P r := Finset.prod_nonneg fun w _ ↦ h0 _ _ _
    refine ((Fintype.equivFin ((T → Bool) × (T → Bool))).symm.sum_comp fun r ↦
      (Matrix.single r.1 r.2 (√(P r) : ℂ))ᴴ * Matrix.single r.1 r.2 (√(P r) : ℂ)).trans ?_
    have h (r : (T → Bool) × (T → Bool)) : (Matrix.single r.1 r.2 (√(P r) : ℂ))ᴴ *
        Matrix.single r.1 r.2 (√(P r) : ℂ) = Matrix.single r.2 r.2 (P r : ℂ) := by
      rw [Matrix.conjTranspose_single, Matrix.single_mul_single_same, Complex.star_def,
        Complex.conj_ofReal, sqrt_mul_sqrt (hP _)]
    simp only [h]
    rw [Fintype.sum_prod_type_right]
    have h2 (x : T → Bool) : ∑ y, Matrix.single x x (P (y, x) : ℂ) = Matrix.single x x 1 := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.single_apply]
      split_ifs
      · exact_mod_cast sum_prod_eq_one fun w : T ↦ h1 w.1 (extendBlock block x)
      · simp
    simp only [h2]
    ext x y
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, ite_and]

/-- The law after one step of the product kernel `q` from the law `p`. -/
def stepLaw (q : V → (V → Bool) → Bool → ℝ) (p : (V → Bool) → ℝ) (y : V → Bool) : ℝ :=
  ∑ x, p x * ∏ v, q v x (y v)

/-- **Action of a classical layer.** If the probabilities `q v x` depend only on the values of `x`
in the block of `v`, the layer takes every state to the diagonal state of the law after one step of
the kernel. No coherence of the input survives. -/
theorem kernelLayer_action (block : V → Fin B) {q : V → (V → Bool) → Bool → ℝ}
    (h0 : ∀ v x b, 0 ≤ q v x b) (h1 : ∀ v x, q v x true + q v x false = 1)
    (hq : ∀ v x y, (∀ w, block w = block v → x w = y w) → q v x = q v y)
    {X : Matrix (V → Bool) (V → Bool) ℂ} (hX : IsDensityOperator X) :
    (kernelLayer block q h0 h1).action X = diagonalState (stepLaw q (law X)) := by
  let L := kernelLayer block q h0 h1
  let E : (V → Bool) × (V → Bool) ≃ L.Selector := (pairSplit block).trans
    (Equiv.piCongrRight fun j : Fin B ↦
      Fintype.equivFin (({w // block w = j} → Bool) × ({w // block w = j} → Bool)))
  let P (r : (V → Bool) × (V → Bool)) : ℝ := ∏ v, q v r.2 (r.1 v)
  have hP (r) : 0 ≤ P r := Finset.prod_nonneg fun w _ ↦ h0 _ _ _
  have hK (r : (V → Bool) × (V → Bool)) :
      L.physicalKraus (E r) = Matrix.single r.1 r.2 (√(P r) : ℂ) := by
    let c (j : Fin B) : ℝ := ∏ w : {w // block w = j}, q w.1 r.2 (r.1 w.1)
    have h2 : (fun j ↦ L.operator j (E r j)) =
        fun j ↦ Matrix.single (L.split r.1 j) (L.split r.2 j) (√(c j) : ℂ) := by
      funext (j : Fin B)
      have hs : (Fintype.equivFin (({w // block w = j} → Bool) × ({w // block w = j} → Bool))).symm
          (Fintype.equivFin _ (pairSplit block r j)) = pairSplit block r j :=
        Equiv.symm_apply_apply _ _
      have hc : c j = ∏ w : {w // block w = j},
          q w.1 (extendBlock block (pairSplit block r j).2) ((pairSplit block r j).1 w) := by
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        rw [hq w.1 r.2 (extendBlock block (pairSplit block r j).2) fun u hu ↦ ?_]
        · rfl
        · simp [extendBlock, hu.trans w.2, pairSplit]
      rw [hc]
      change Matrix.single
        ((Fintype.equivFin (({w // block w = j} → Bool) × ({w // block w = j} → Bool))).symm
          (Fintype.equivFin _ (pairSplit block r j))).1
        ((Fintype.equivFin (({w // block w = j} → Bool) × ({w // block w = j} → Bool))).symm
          (Fintype.equivFin _ (pairSplit block r j))).2 (√(∏ w : {w // block w = j}, q w.1
            (extendBlock block ((Fintype.equivFin _).symm
              (Fintype.equivFin _ (pairSplit block r j))).2) (((Fintype.equivFin _).symm
              (Fintype.equivFin _ (pairSplit block r j))).1 w)) : ℂ) = _
      rw [hs]
      rfl
    have h3 : ∏ j : Fin B, (√(c j) : ℂ) = √(P r) := by
      rw [← Complex.ofReal_prod, ← Real.sqrt_prod _ fun j _ ↦ Finset.prod_nonneg fun w _ ↦ h0 _ _ _]
      congr 2
      exact Fintype.prod_fiberwise block fun v ↦ q v r.2 (r.1 v)
    rw [WireLayer.physicalKraus, h2, tensor_single]
    have h4 : ∏ j : Fin L.blocks, (√(c j) : ℂ) = √(P r) := h3
    rw [h4]
    ext x z
    simp [pull, Matrix.single_apply]
  have h2 : L.action X = ∑ a, L.physicalKraus a * X * (L.physicalKraus a)ᴴ :=
    (Fintype.equivFin L.Selector).symm.sum_comp
      (fun a ↦ L.physicalKraus a * X * (L.physicalKraus a)ᴴ)
  have h3 (r : (V → Bool) × (V → Bool)) : L.physicalKraus (E r) * X * (L.physicalKraus (E r))ᴴ =
      Matrix.single r.1 r.1 (P r * X r.2 r.2) := by
    rw [hK, Matrix.conjTranspose_single, Matrix.single_mul_mul_single, Complex.star_def,
      Complex.conj_ofReal, mul_right_comm, sqrt_mul_sqrt (hP _)]
  have hd (x) : X x x = (law X x : ℂ) := (hX.1.isHermitian.coe_re_apply_self x).symm
  change L.action X = _
  rw [h2, ← E.sum_comp, Fintype.sum_prod_type]
  simp only [h3]
  ext a b
  simp only [Matrix.sum_apply, Matrix.single_apply, diagonalState, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [and_self, ite_true]
    rw [Finset.sum_eq_single a (fun y _ hy ↦ by simp [hy]) (by simp)]
    simp only [ite_true, stepLaw, P, hd]
    push_cast
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  · rw [ite_eq_right hab]
    exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦
      ite_eq_right fun h ↦ hab (h.1.symm.trans h.2)

/-- The law after one step is a probability law. -/
theorem isLaw_stepLaw {q : V → (V → Bool) → Bool → ℝ} (h0 : ∀ v x b, 0 ≤ q v x b)
    (h1 : ∀ v x, q v x true + q v x false = 1) {p : (V → Bool) → ℝ} (hp : IsLaw p) :
    IsLaw (stepLaw q p) := by
  refine ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦
    mul_nonneg (hp.nonneg x) (Finset.prod_nonneg fun v _ ↦ h0 _ _ _), ?_⟩
  simp only [stepLaw]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_prod_eq_one fun v ↦ h1 v _, mul_one, hp.sum_eq_one]

end Kernel

/-! ## Heat-bath updates -/

/-- **Heat-bath dynamics on a graph.** The update at `v` sets the spin at `v` to `true` with
probability `up v x`, where `x` is the current configuration. This probability depends only on the
spins at the neighbours of `v`. -/
structure HeatBath (G : SimpleGraph V) where
  /-- The probability of `true` in the update at a site. -/
  up : V → (V → Bool) → ℝ
  /-- Probabilities are nonnegative. -/
  nonneg : ∀ v x, 0 ≤ up v x
  /-- Probabilities are at most one. -/
  le_one : ∀ v x, up v x ≤ 1
  /-- The update reads the neighbours only. -/
  congr : ∀ v x y, (∀ w, G.Adj v w → x w = y w) → up v x = up v y

namespace HeatBath

variable {G : SimpleGraph V} (U : HeatBath G)

/-- The probability of the value `b` in the update at `v`. -/
def prob (v : V) (x : V → Bool) (b : Bool) : ℝ := if b then U.up v x else 1 - U.up v x

/-- The update at `v` as an operator on functions of the configuration. -/
def update (v : V) (f : (V → Bool) → ℝ) (x : V → Bool) : ℝ :=
  U.up v x * f (Function.update x v true) + (1 - U.up v x) * f (Function.update x v false)

/-- The product kernel that updates the sites of `A` at the same time and keeps the others. -/
def layerProb (A : Finset V) (v : V) (x : V → Bool) (b : Bool) : ℝ :=
  if v ∈ A then U.prob v x b else if x v = b then 1 else 0

omit [Fintype V] in
/-- The probabilities of the product kernel are nonnegative. -/
theorem layerProb_nonneg (A : Finset V) (v : V) (x : V → Bool) (b : Bool) :
    0 ≤ U.layerProb A v x b := by
  have h0 := U.nonneg v x
  have h1 := U.le_one v x
  unfold layerProb prob
  split_ifs <;> linarith

omit [Fintype V] in
/-- The probabilities of the two values of a spin sum to one. -/
theorem layerProb_add (A : Finset V) (v : V) (x : V → Bool) :
    U.layerProb A v x true + U.layerProb A v x false = 1 := by
  unfold layerProb prob
  cases x v <;> split_ifs <;> simp_all

/-- **Simultaneous updates are successive updates.** If no two sites of the list are neighbours,
updating them at the same time has the same effect as updating them one after the other. -/
theorem sum_layerProb_mul {l : List V} (hl : l.Nodup) (hG : ∀ v ∈ l, ∀ w ∈ l, ¬G.Adj v w)
    (f : (V → Bool) → ℝ) (x : V → Bool) :
    ∑ y, (∏ v, U.layerProb l.toFinset v x (y v)) * f y = l.foldr U.update f x := by
  induction l generalizing x with
  | nil =>
    rw [Finset.sum_eq_single x]
    · simp [layerProb]
    · intro y _ hy
      obtain ⟨v, hv⟩ := Function.ne_iff.mp hy
      rw [Finset.prod_eq_zero (Finset.mem_univ v), zero_mul]
      simp [layerProb, hv.symm]
    · simp
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    have ih' := ih hl' fun v hv w hw ↦ hG v (by simp [hv]) w (by simp [hw])
    rw [List.foldr_cons, update, ← ih', ← ih', Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    let R : ℝ := ∏ w ∈ Finset.univ.erase a, U.layerProb (a :: l).toFinset w x (y w)
    have h1 : ∏ v, U.layerProb (a :: l).toFinset v x (y v) = U.prob a x (y a) * R := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
      congr 1
      simp [layerProb]
    have h2 (b : Bool) : ∏ v, U.layerProb l.toFinset v (Function.update x a b) (y v) =
        (if b = y a then 1 else 0) * R := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
      congr 1
      · simp [layerProb, ha]
      · refine Finset.prod_congr rfl fun w hw ↦ ?_
        have hwa := Finset.ne_of_mem_erase hw
        by_cases hwl : w ∈ l
        · have hc : U.up w (Function.update x a b) = U.up w x := U.congr _ _ _ fun u hu ↦
            Function.update_of_ne
              (fun h : u = a ↦ hG w (by simp [hwl]) a (by simp) (h ▸ hu)) _ _
          simp [layerProb, prob, hwl, hc]
        · simp [layerProb, hwl, hwa]
    rw [h1, h2, h2]
    cases y a <;> simp [prob] <;> ring

/-! ### Oscillations -/

/-- `c y` bounds the change of `f` if only the spin at `y` changes. -/
def OscLE (f : (V → Bool) → ℝ) (c : V → ℝ) : Prop :=
  ∀ (y : V) (σ τ : V → Bool), (∀ z, z ≠ y → σ z = τ z) → |f σ - f τ| ≤ c y

omit [Fintype V] in
/-- **One update.** If a change of the spin at `y` changes the probabilities at `v` by at most
`C v y`, the update at `v` removes the oscillation at `v` and adds `C v y` times it at `y`. -/
theorem OscLE.update {U : HeatBath G} {C : V → V → ℝ}
    (hC : ∀ (v y : V) (σ τ : V → Bool), (∀ z, z ≠ y → σ z = τ z) → |U.up v σ - U.up v τ| ≤ C v y)
    {f : (V → Bool) → ℝ} {c : V → ℝ} (hf : OscLE f c) (v : V) :
    OscLE (U.update v f) (MarkovSemigroups.sweepStep C v c) := by
  intro y σ τ h
  by_cases hy : y = v
  · subst hy
    have h1 (b : Bool) : Function.update σ y b = Function.update τ y b := funext fun z ↦ by
      by_cases hz : z = y
      · subst hz; simp
      · simp [hz, h z hz]
    have h2 : U.up y σ = U.up y τ := U.congr _ _ _ fun w hw ↦ h w hw.ne'
    simp [HeatBath.update, h1, h2]
  · rw [MarkovSemigroups.sweepStep_of_ne C hy]
    have h1 (b : Bool) : |f (Function.update σ v b) - f (Function.update τ v b)| ≤ c y := by
      refine hf y _ _ fun z hz ↦ ?_
      by_cases hzv : z = v
      · subst hzv; simp
      · simp [hzv, h z hz]
    have h2 : |f (Function.update τ v true) - f (Function.update τ v false)| ≤ c v :=
      hf v _ _ fun z hz ↦ by simp [hz]
    have h3 := hC v y σ τ h
    have h0 := U.nonneg v σ
    have h0' := U.le_one v σ
    have he : U.update v f σ - U.update v f τ =
        U.up v σ * (f (Function.update σ v true) - f (Function.update τ v true)) +
        (1 - U.up v σ) * (f (Function.update σ v false) - f (Function.update τ v false)) +
        (U.up v σ - U.up v τ) *
          (f (Function.update τ v true) - f (Function.update τ v false)) := by
      unfold HeatBath.update; ring
    rw [he]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h0')]
    have h4 := mul_le_mul_of_nonneg_left (h1 true) h0
    have h5 := mul_le_mul_of_nonneg_left (h1 false) (sub_nonneg.mpr h0')
    have h6 := mul_le_mul h3 h2 (abs_nonneg _) ((abs_nonneg _).trans h3)
    linarith

/-- **Dobrushin contraction over one sweep.** If the rows of `C` sum to at most `α ≤ 1`, updating a
list that contains every site multiplies the total oscillation by at most `α`. -/
theorem exists_oscLE_foldr {U : HeatBath G} {C : V → V → ℝ}
    (hC : ∀ (v y : V) (σ τ : V → Bool), (∀ z, z ≠ y → σ z = τ z) → |U.up v σ - U.up v τ| ≤ C v y)
    (hC0 : ∀ v y, 0 ≤ C v y) {α : ℝ} (hα : α ≤ 1) (hrow : ∀ v, ∑ y, C v y ≤ α) {l : List V}
    (hl : ∀ v, v ∈ l) {f : (V → Bool) → ℝ} {c : V → ℝ} (hc : ∀ y, 0 ≤ c y) (hf : OscLE f c) :
    ∃ c' : V → ℝ, (∀ y, 0 ≤ c' y) ∧ OscLE (l.foldr U.update f) c' ∧ ∑ y, c' y ≤ α * ∑ y, c y := by
  have h1 : MarkovSemigroups.sweep C l.reverse c =
      l.foldr (fun v c ↦ MarkovSemigroups.sweepStep C v c) c := List.foldl_reverse
  have hfin (v : V) : (Function.support (C v)).Finite := Set.toFinite _
  refine ⟨MarkovSemigroups.sweep C l.reverse c,
    (MarkovSemigroups.sweep_induction hC0 hfin (P := fun _ ↦ True) (fun _ _ _ _ _ ↦ trivial)
      l.reverse hc (Set.toFinite _) trivial).1, ?_, ?_⟩
  · rw [h1]
    clear h1 hl
    induction l with
    | nil => exact hf
    | cons v l ih => exact ih.update hC v
  · have h := MarkovSemigroups.tsum_sweep_le hC0 hfin hα
      (fun v ↦ by rw [tsum_fintype]; exact hrow v) (l := l.reverse) hc fun y _ ↦ by simp [hl]
    simpa only [tsum_fintype] using h

end HeatBath

/-! ## Colours and blocks -/

section Colour

variable {κ : Type*} [DecidableEq κ]

/-- The block of a wire in the layer of colour `a`. -/
def starBlock (G : SimpleGraph V) (col : V → κ) (a : κ) (w : V) : Fin (Fintype.card (V ⊕ V)) :=
  Fintype.equivFin (V ⊕ V) (centre G col a w)

/-- A block is a single wire or lies in one star. -/
theorem starBlock_cases {G : SimpleGraph V} {col : V → κ} {a : κ} (w : V) :
    (∀ u, starBlock G col a u = starBlock G col a w → u = w) ∨
      ∃ x, ∀ u, starBlock G col a u = starBlock G col a w → x = u ∨ G.Adj x u := by
  have hinj (u) (h : starBlock G col a u = starBlock G col a w) :
      centre G col a u = centre G col a w := (Fintype.equivFin (V ⊕ V)).injective h
  by_cases hw : ∃ x, col x = a ∧ (x = w ∨ G.Adj x w)
  · refine Or.inr ⟨hw.choose, fun u hu ↦ ?_⟩
    have h := hinj u hu
    by_cases hu' : ∃ x, col x = a ∧ (x = u ∨ G.Adj x u)
    · rw [centre, centre, dite_eq_left hu', dite_eq_left hw] at h
      rw [← Sum.inl.inj h]
      exact hu'.choose_spec.2
    · rw [centre, centre, dite_eq_right hu', dite_eq_left hw] at h
      cases h
  · refine Or.inl fun u hu ↦ ?_
    have h := hinj u hu
    by_cases hu' : ∃ x, col x = a ∧ (x = u ∨ G.Adj x u)
    · rw [centre, centre, dite_eq_left hu', dite_eq_right hw] at h
      cases h
    · rw [centre, centre, dite_eq_right hu', dite_eq_right hw] at h
      exact Sum.inr.inj h

namespace HeatBath

variable {G : SimpleGraph V} (U : HeatBath G) (col : V → κ)

/-- The sites of one colour. -/
def sites (a : κ) : Finset V := Finset.univ.filter fun v ↦ col v = a

/-- The layer that updates all sites of the colour `a`. Its blocks are the stars of these sites and
single wires. -/
def colourLayer (a : κ) : WireLayer V Bool :=
  kernelLayer (starBlock G col a) (U.layerProb (sites col a)) (U.layerProb_nonneg _)
    (U.layerProb_add _)

variable {col}

/-- **Action of the layer of one colour.** -/
theorem colourLayer_action (hcol : IsStarColouring G col) (a : κ)
    {X : Matrix (V → Bool) (V → Bool) ℂ} (hX : IsDensityOperator X) :
    (U.colourLayer col a).action X =
      diagonalState (stepLaw (U.layerProb (sites col a)) (law X)) := by
  refine kernelLayer_action _ _ _ (fun v x y h ↦ ?_) hX
  funext b
  have hv : x v = y v := h v rfl
  by_cases hva : v ∈ sites col a
  · have hc : col v = a := (Finset.mem_filter.mp hva).2
    have hu : U.up v x = U.up v y := U.congr _ _ _ fun w hw ↦ h w <| by
      subst hc
      rw [starBlock, starBlock, centre_eq hcol (Or.inr hw), centre_eq hcol (Or.inl rfl)]
    simp [layerProb, prob, hva, hu]
  · simp [layerProb, hva, hv]

/-- Means after the layer of one colour are means of the function after the updates. -/
theorem mean_colourLayer (hcol : IsStarColouring G col) (a : κ)
    {X : Matrix (V → Bool) (V → Bool) ℂ} (hX : IsDensityOperator X) (f : (V → Bool) → ℝ) :
    mean (law ((U.colourLayer col a).action X)) f =
      mean (law X) ((sites col a).toList.foldr U.update f) := by
  have hc {v : V} (hv : v ∈ (sites col a).toList) : col v = a :=
    (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).2
  have h (x) := U.sum_layerProb_mul (l := (sites col a).toList) (Finset.nodup_toList _)
    (fun v hv w hw hvw ↦ hvw.ne
      (hcol v w w ((hc hv).trans (hc hw).symm) (Or.inr hvw) (Or.inl rfl))) f x
  rw [U.colourLayer_action hcol a hX, law_diagonalState]
  simp only [mean, stepLaw, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← h x, Finset.toList_toFinset, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ mul_assoc _ _ _

/-- The blocks of the layer of one colour have at most `Δ + 1` wires on a graph with degrees at
most `Δ`. -/
theorem colourLayer_blockSizeLE [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (a : κ) :
    (U.colourLayer col a).BlockSizeLE (Δ + 1) := by
  suffices key : ∀ j, Fintype.card {w // starBlock G col a w = j} ≤ Δ + 1 from key
  intro j
  rw [Fintype.card_subtype]
  rcases (Finset.univ.filter fun w ↦ starBlock G col a w = j).eq_empty_or_nonempty with h | ⟨w, hw⟩
  · simp [h]
  obtain rfl := (Finset.mem_filter.mp hw).2
  rcases starBlock_cases (G := G) (col := col) (a := a) w with h | ⟨x, h⟩
  · refine (Finset.card_le_card (t := {w}) fun u hu ↦ ?_).trans (by simp)
    exact Finset.mem_singleton.mpr (h u (Finset.mem_filter.mp hu).2)
  · refine (Finset.card_le_card (t := insert x (G.neighborFinset x)) fun u hu ↦ ?_).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hΔ x) 1))
    rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
    exact (h u (Finset.mem_filter.mp hu).2).imp Eq.symm id

/-- Two wires of one block are equal or lie in one star. -/
theorem colourLayer_block {a : κ} {u w : V}
    (h : (U.colourLayer col a).blockOf u = (U.colourLayer col a).blockOf w) :
    u = w ∨ ∃ x, (x = u ∨ G.Adj x u) ∧ (x = w ∨ G.Adj x w) := by
  rcases starBlock_cases (G := G) (col := col) (a := a) w with h1 | ⟨x, h1⟩
  · exact Or.inl (h1 u h)
  · exact Or.inr ⟨x, h1 u h, h1 w rfl⟩

variable [Fintype κ]

variable (col) in
/-- The circuit of `k` sweeps: in each sweep every colour is updated once. -/
def sweeps (k : ℕ) : List (WireLayer V Bool) :=
  (List.replicate k (Finset.univ : Finset κ).toList).flatten.map (U.colourLayer col)

/-- The depth of `k` sweeps is `k` times the number of colours. -/
theorem length_sweeps (k : ℕ) : (U.sweeps col k).length = k * Fintype.card κ := by
  simp [sweeps, Finset.card_univ]

/-- Every layer of a sweep is the layer of a colour. -/
theorem mem_sweeps {k : ℕ} {L : WireLayer V Bool} (h : L ∈ U.sweeps col k) :
    ∃ a, L = U.colourLayer col a := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp h
  exact ⟨a, rfl⟩

omit [Fintype κ] in
private theorem mean_run (hcol : IsStarColouring G col) (as : List κ)
    {X : Matrix (V → Bool) (V → Bool) ℂ} (hX : IsDensityOperator X) (f : (V → Bool) → ℝ) :
    mean (law (run (as.map (U.colourLayer col)) X)) f =
      mean (law X) ((as.flatMap fun a ↦ (sites col a).toList).foldr U.update f) := by
  induction as generalizing X with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, List.foldr_append, ← U.mean_colourLayer hcol a hX]
    exact ih ((U.colourLayer col a).action_density hX)

omit [Fintype κ] in
private theorem run_eq_diagonal (hcol : IsStarColouring G col) {as : List κ} (has : as ≠ [])
    {X : Matrix (V → Bool) (V → Bool) ℂ} (hX : IsDensityOperator X) :
    ∃ p, run (as.map (U.colourLayer col)) X = diagonalState p := by
  induction as generalizing X with
  | nil => exact absurd rfl has
  | cons a as ih =>
    rcases eq_or_ne as [] with rfl | h
    · exact ⟨_, U.colourLayer_action hcol a hX⟩
    · exact ih h ((U.colourLayer col a).action_density hX)

/-- After at least one sweep the state is diagonal. -/
theorem run_sweeps_eq_diagonal [Nonempty κ] (hcol : IsStarColouring G col) {k : ℕ} (hk : k ≠ 0)
    {X : Matrix (V → Bool) (V → Bool) ℂ} (hX : IsDensityOperator X) :
    run (U.sweeps col k) X = diagonalState (law (run (U.sweeps col k) X)) := by
  obtain ⟨p, hp⟩ := U.run_eq_diagonal hcol
    (as := (List.replicate k (Finset.univ : Finset κ).toList).flatten) (fun h ↦ by
      have h1 := congrArg List.length h
      simp [hk, Finset.card_univ] at h1) hX
  have hp' : run (U.sweeps col k) X = diagonalState p := hp
  rw [hp', law_diagonalState]

/-- **Convergence of the sweeps.** Let `π` be a law that is invariant under every update, and let
the rows of `C` sum to at most `α ≤ 1`. For a function with oscillations `c`, the mean after `k`
sweeps from any state differs from the mean under `π` by at most `α ^ k ∑ c`. -/
theorem abs_mean_sweeps_sub_le {C : V → V → ℝ}
    (hC : ∀ (v y : V) (σ τ : V → Bool), (∀ z, z ≠ y → σ z = τ z) → |U.up v σ - U.up v τ| ≤ C v y)
    (hC0 : ∀ v y, 0 ≤ C v y) {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1) (hrow : ∀ v, ∑ y, C v y ≤ α)
    (hcol : IsStarColouring G col) {π : (V → Bool) → ℝ} (hπ : IsLaw π)
    (hinv : ∀ v f, mean π (U.update v f) = mean π f) (k : ℕ)
    {X : Matrix (V → Bool) (V → Bool) ℂ} (hX : IsDensityOperator X) {f : (V → Bool) → ℝ}
    {c : V → ℝ} (hc : ∀ y, 0 ≤ c y) (hf : OscLE f c) :
    |mean (law (run (U.sweeps col k) X)) f - mean π f| ≤ α ^ k * ∑ y, c y := by
  let S : List V := (Finset.univ : Finset κ).toList.flatMap fun a ↦ (sites col a).toList
  have hS (v : V) : v ∈ S := List.mem_flatMap.mpr ⟨col v, by simp, by simp [sites]⟩
  let F (k : ℕ) := ((List.replicate k (Finset.univ : Finset κ).toList).flatten.flatMap
    fun a ↦ (sites col a).toList).foldr U.update f
  have hF (k : ℕ) : F (k + 1) = S.foldr U.update (F k) := by
    simp only [F, S, List.replicate_succ, List.flatten_cons, List.flatMap_append, List.foldr_append]
  have h1 : ∃ c' : V → ℝ, (∀ y, 0 ≤ c' y) ∧ OscLE (F k) c' ∧ ∑ y, c' y ≤ α ^ k * ∑ y, c y := by
    induction k with
    | zero => exact ⟨c, hc, by simpa [F] using hf, by simp⟩
    | succ k ih =>
      obtain ⟨c', h1, h2, h3⟩ := ih
      obtain ⟨c'', h4, h5, h6⟩ := exists_oscLE_foldr hC hC0 hα hrow hS h1 h2
      refine ⟨c'', h4, by rw [hF]; exact h5, h6.trans ?_⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 hα0
  have h2 : mean π (F k) = mean π f := by
    have h (l : List V) : mean π (l.foldr U.update f) = mean π f := by
      induction l with
      | nil => rfl
      | cons v l ih => rw [List.foldr_cons, hinv, ih]
    exact h _
  obtain ⟨c', -, h3, h4⟩ := h1
  refine le_trans ?_ h4
  have h5 (x y) : |F k x - F k y| ≤ ∑ v, c' v :=
    MarkovSemigroups.abs_sub_le_sum_of_eq_off h3 Finset.univ x y fun z hz ↦
      absurd (Finset.mem_univ z) hz
  have hp := isLaw_law hX
  rw [sweeps, U.mean_run hcol _ hX, ← h2]
  change |mean (law X) (F k) - mean π (F k)| ≤ _
  have h6 : mean (law X) (F k) - mean π (F k) =
      ∑ x, ∑ y, law X x * π y * (F k x - F k y) := by
    have h7 (x y) : law X x * π y * (F k x - F k y) =
      law X x * F k x * π y - law X x * (π y * F k y) := by ring
    simp only [h7, Finset.sum_sub_distrib, ← Finset.mul_sum, hπ.sum_eq_one, mul_one,
      ← Finset.sum_mul, hp.sum_eq_one, one_mul, mean]
  rw [h6]
  calc _ ≤ ∑ x, ∑ y, |law X x * π y * (F k x - F k y)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x, ∑ y, law X x * π y * ∑ v, c' v := by
        refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
        have h8 := mul_nonneg (hp.nonneg x) (hπ.nonneg y)
        rw [abs_mul, abs_of_nonneg h8]
        exact mul_le_mul_of_nonneg_left (h5 x y) h8
    _ = ∑ v, c' v := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, hπ.sum_eq_one, mul_one, hp.sum_eq_one,
          one_mul]

end HeatBath

end Colour

/-! ## Trace distance of diagonal states -/

section Distance

/-- If the mean of every function with values in `[0, 1]` is larger by at most `ε` under `p` than
under `p'`, the diagonal states of the two laws have trace distance at most `ε`. -/
theorem traceDist_diagonalState_le {p p' : (V → Bool) → ℝ} (hp : IsLaw p) (hp' : IsLaw p') {ε : ℝ}
    (h : ∀ f : (V → Bool) → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) → mean p f - mean p' f ≤ ε) :
    traceDist (diagonalState p) (diagonalState p') ≤ ε := by
  let a (x : V → Bool) : ℝ := max (p x - p' x) 0
  let b (x : V → Bool) : ℝ := max (p' x - p x) 0
  have hab (x) : a x - b x = p x - p' x := by
    simp only [a, b]
    rcases le_total (p x) (p' x) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hpsd {c : (V → Bool) → ℝ} (hc : ∀ x, 0 ≤ c x) : (diagonalState c).PosSemidef :=
    Matrix.PosSemidef.diagonal fun x ↦ Complex.zero_le_real.mpr (hc x)
  have htr {c : (V → Bool) → ℝ} (hc : ∀ x, 0 ≤ c x) : traceNorm (diagonalState c) = ∑ x, c x := by
    rw [traceNorm_posSemidef (hpsd hc), diagonalState, Matrix.trace_diagonal]
    norm_cast
  have ha0 (x) : 0 ≤ a x := le_max_right _ _
  have hb0 (x) : 0 ≤ b x := le_max_right _ _
  have h1 : diagonalState p - diagonalState p' = diagonalState a + -diagonalState b := by
    rw [← sub_eq_add_neg]
    simp only [diagonalState, Matrix.diagonal_sub]
    congr 1
    funext x
    exact_mod_cast (hab x).symm
  have h2 : ∑ x, a x = ∑ x, b x := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp only [hab, Finset.sum_sub_distrib, hp.sum_eq_one, hp'.sum_eq_one, sub_self]
  have h3 : ∑ x, a x ≤ ε := by
    refine le_trans (le_of_eq ?_) (h (fun x ↦ if p' x ≤ p x then 1 else 0)
      (fun x ↦ by split_ifs <;> norm_num) fun x ↦ by split_ifs <;> norm_num)
    rw [mean, mean, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [a]
    split_ifs with hx
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring
  have h4 := traceNorm_triangle (diagonalState a) (-diagonalState b)
  rw [traceNorm_neg, htr ha0, htr hb0] at h4
  rw [traceDist, h1]
  linarith

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [DecidableEq W] in
/-- The reduced state of a diagonal state is diagonal. -/
theorem reducedState_diagonalState (e : W ↪ V) (p : (V → Bool) → ℝ) :
    reducedState e (diagonalState p) =
      diagonalState (law (reducedState e (diagonalState p))) := by
  classical
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [diagonalState, Matrix.diagonal_apply_eq, law, reducedState, Matrix.sum_apply,
      Matrix.submatrix_apply]
    norm_cast
  · have h (z) : (splitWires (Q := Bool) e).symm (a, z) ≠ (splitWires e).symm (b, z) := fun h ↦
      hab (Prod.ext_iff.mp ((splitWires e).symm.injective h)).1
    simp only [diagonalState, Matrix.diagonal_apply_ne _ hab, reducedState, Matrix.sum_apply,
      Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ (h _), Finset.sum_const_zero]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Distance after `k` sweeps.** Let `π` be invariant under every update, and let the rows of the
influence matrix `C` sum to at most `α ≤ 1`. Let `p'` be a law of the spins at the wires `W` such
that the means under `π` of functions of these spins with values in `[0, 1]` exceed those under `p'`
by at most `δ`. Then after `k ≥ 1` sweeps from any state the reduced state of the wires `W` is at
trace distance at most `α ^ k |W| + δ` from the diagonal state of `p'`. -/
theorem HeatBath.traceDist_sweeps_le [Nonempty κ] {G : SimpleGraph V} (U : HeatBath G) {col : V → κ}
    {C : V → V → ℝ}
    (hC : ∀ (v y : V) (σ τ : V → Bool), (∀ z, z ≠ y → σ z = τ z) → |U.up v σ - U.up v τ| ≤ C v y)
    (hC0 : ∀ v y, 0 ≤ C v y) {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1) (hrow : ∀ v, ∑ y, C v y ≤ α)
    (hcol : IsStarColouring G col) {π : (V → Bool) → ℝ} (hπ : IsLaw π)
    (hinv : ∀ v f, mean π (U.update v f) = mean π f) {k : ℕ} (hk : k ≠ 0) (e : W ↪ V)
    {p' : (W → Bool) → ℝ} (hp' : IsLaw p') {δ : ℝ}
    (hδ : ∀ g : (W → Bool) → ℝ, (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) →
      mean π (fun x ↦ g fun w ↦ x (e w)) - mean p' g ≤ δ)
    {X : Matrix (V → Bool) (V → Bool) ℂ} (hX : IsDensityOperator X) :
    traceDist (reducedState e (run (U.sweeps col k) X)) (diagonalState p') ≤
      α ^ k * Fintype.card W + δ := by
  have hd := reducedState_density e (run_density (U.sweeps col k) hX)
  have h1 : reducedState e (run (U.sweeps col k) X) =
      diagonalState (law (reducedState e (run (U.sweeps col k) X))) := by
    rw [U.run_sweeps_eq_diagonal hcol hk hX]
    exact reducedState_diagonalState e _
  rw [h1]
  refine traceDist_diagonalState_le (isLaw_law hd) hp' fun g hg0 hg1 ↦ ?_
  classical
  have hosc : OscLE (fun x : V → Bool ↦ g fun w ↦ x (e w))
      fun y ↦ if y ∈ Finset.univ.map e then 1 else 0 := by
    intro y σ τ h
    beta_reduce
    split_ifs with hy
    · exact abs_sub_le_iff.mpr ⟨by linarith [hg1 fun w ↦ σ (e w), hg0 fun w ↦ τ (e w)],
        by linarith [hg1 fun w ↦ τ (e w), hg0 fun w ↦ σ (e w)]⟩
    · have he : (fun w ↦ σ (e w)) = fun w ↦ τ (e w) := funext fun w ↦ h _ fun hw ↦ hy (by
        rw [← hw]; simp)
      simp [he]
  have h2 := U.abs_mean_sweeps_sub_le hC hC0 hα0 hα hrow hcol hπ hinv k hX
    (fun y ↦ by split_ifs <;> norm_num) hosc
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_map, Finset.card_univ,
    nsmul_eq_mul, mul_one] at h2
  rw [mean_law_reducedState]
  linarith [le_abs_self (mean (law (run (U.sweeps col k) X)) (fun x ↦ g fun w ↦ x (e w)) -
    mean π fun x ↦ g fun w ↦ x (e w)), hδ g hg0 hg1]

end Distance

/-! ## The colouring of the lattice -/

section Lattice

open IsingPhaseTransition (nbr nbr_ne nbr_injective field isingSpec_site_prob tvDist_isingSpec)
open IsingOrder (Config cube glue glue_mem glue_notMem boxLaw isingSpec)
open IsingCircuitDepth
open MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem nbr_symm {x y : ι → ℤ} {p : ι × Bool} (h : nbr x p = y) :
    nbr y (p.1, !p.2) = x := by
  subst h
  rw [nbr, nbr, IsingContour.shift_shift]
  cases p.2 <;> simp [IsingContour.shift_zero]

/-- The graph of the nearest neighbour bonds inside the cube of side `2 n + 1`. -/
def boxGraph (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) : SimpleGraph (cube ι n) where
  Adj x y := ∃ p, nbr x.1 p = y.1
  symm := ⟨fun _ _ ⟨p, h⟩ ↦ ⟨(p.1, !p.2), nbr_symm h⟩⟩
  loopless := ⟨fun x ⟨p, h⟩ ↦ nbr_ne x.1 p h⟩

/-- The step of the colour along the bond in the direction `p`. -/
private def colourStep (p : ι × Bool) : ℤ :=
  if p.2 then (Fintype.equivFin ι p.1 : ℤ) + 1 else -((Fintype.equivFin ι p.1 : ℤ) + 1)

/-- The colour `∑ i, i xᵢ` of a site, with the directions numbered by `1, …, d`, before reduction
modulo `2 d + 1`. -/
private def colourSum (x : ι → ℤ) : ℤ := ∑ i, ((Fintype.equivFin ι i : ℤ) + 1) * x i

private theorem colourSum_nbr (x : ι → ℤ) (p : ι × Bool) :
    colourSum (nbr x p) = colourSum x + colourStep p := by
  have h (i : ι) : ((Fintype.equivFin ι i : ℤ) + 1) * nbr x p i =
      ((Fintype.equivFin ι i : ℤ) + 1) * x i + if i = p.1 then colourStep p else 0 := by
    rw [nbr, IsingContour.shift_apply]
    split_ifs with h1 h2
    · subst h1; simp [colourStep, h2]; ring
    · subst h1; simp [colourStep, h2]; ring
    · simp
  simp only [colourSum, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [DecidableEq ι] in
private theorem colourStep_bounds (p : ι × Bool) : colourStep p ≠ 0 ∧
    |colourStep p| ≤ Fintype.card ι := by
  have h := (Fintype.equivFin ι p.1).2
  rw [abs_le]
  unfold colourStep
  split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> omega

omit [DecidableEq ι] in
private theorem colourStep_injective : Function.Injective (colourStep (ι := ι)) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  simp only [colourStep] at h
  have hij : (Fintype.equivFin ι i : ℕ) = Fintype.equivFin ι j := by
    cases b <;> cases c <;> simp at h <;> omega
  have hij' : i = j := (Fintype.equivFin ι).injective (Fin.ext hij)
  subst hij'
  cases b <;> cases c <;> simp at h ⊢ <;> omega

/-- The colour of a site of the cube: `∑ i, i xᵢ` modulo `2 d + 1`. -/
def latticeColour (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) (x : cube ι n) :
    ZMod (2 * Fintype.card ι + 1) := (colourSum x.1 : ℤ)

/-- **The stars of the sites of one colour are disjoint.** With `2 d + 1` colours the sites of one
colour have disjoint stars, where the star of a site consists of the site and its neighbours. -/
theorem isStarColouring_latticeColour (n : ℕ) :
    IsStarColouring (boxGraph ι n) (latticeColour ι n) := by
  have hrep (x z : cube ι n) (h : x = z ∨ (boxGraph ι n).Adj x z) :
      (x = z ∧ colourSum x.1 = colourSum z.1) ∨ ∃ p, x.1 = nbr z.1 p ∧
        colourSum x.1 = colourSum z.1 + colourStep p := by
    rcases h with rfl | ⟨p, hp⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · have h1 := nbr_symm hp
      exact Or.inr ⟨(p.1, !p.2), h1.symm, by rw [← colourSum_nbr, h1]⟩
  intro x y z hxy hx hy
  have hdvd : ((2 * Fintype.card ι + 1 : ℕ) : ℤ) ∣ colourSum y.1 - colourSum x.1 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hxy
  have hzero (h : |colourSum y.1 - colourSum x.1| ≤ 2 * Fintype.card ι) :
      colourSum y.1 - colourSum x.1 = 0 :=
    Int.eq_zero_of_abs_lt_dvd hdvd (by push_cast; omega)
  have hy' := hrep y z hy
  rcases hrep x z hx with ⟨rfl, -⟩ | ⟨p, hp, hp'⟩ <;>
    rcases hy' with ⟨rfl, hq'⟩ | ⟨q, hq, hq'⟩
  · rfl
  · obtain ⟨h1, h2⟩ := colourStep_bounds q
    rw [hq', add_sub_cancel_left] at hzero
    exact absurd (hzero (by omega)) h1
  · obtain ⟨h1, h2⟩ := colourStep_bounds p
    rw [hp', sub_add_cancel_left, abs_neg] at hzero
    exact absurd (neg_eq_zero.mp (hzero (by omega))) h1
  · obtain ⟨-, h1⟩ := colourStep_bounds p
    obtain ⟨-, h2⟩ := colourStep_bounds q
    have h3 : colourSum y.1 - colourSum x.1 = colourStep q - colourStep p := by
      rw [hp', hq']; ring
    rw [h3] at hzero
    have h4 := hzero (by
      rw [abs_le] at h1 h2 ⊢
      constructor <;> omega)
    have h5 : q = p := colourStep_injective (by omega)
    exact Subtype.ext (by rw [hp, hq, h5])

/-! ## The heat bath of the Ising model in a cube -/

private theorem field_congr {σ τ : Config ι} {x : ι → ℤ} (h : ∀ p, σ (nbr x p) = τ (nbr x p)) :
    field σ x = field τ x := Finset.sum_congr rfl fun p _ ↦ by rw [h p]

/-- **Heat bath for the Ising model in the cube of side `2 n + 1` with the spins `η` outside.** The
update at `x` draws the spin at `x` from its law given the neighbouring spins. -/
def isingHeatBath (β : ℝ) (n : ℕ) (η : Config ι) : HeatBath (boxGraph ι n) where
  up x ξ := (1 + Real.tanh (β * field (glue (cube ι n) ξ η) x.1)) / 2
  nonneg x ξ := by linarith [Real.neg_one_lt_tanh (β * field (glue (cube ι n) ξ η) x.1)]
  le_one x ξ := by linarith [Real.tanh_lt_one (β * field (glue (cube ι n) ξ η) x.1)]
  congr x ξ ζ h := by
    rw [field_congr fun p ↦ ?_]
    by_cases hp : nbr x.1 p ∈ cube ι n
    · rw [glue_mem _ _ hp, glue_mem _ _ hp, h ⟨_, hp⟩ ⟨p, rfl⟩]
    · rw [glue_notMem _ _ hp, glue_notMem _ _ hp]

/-- The influence of the spin at `y` on the update at `x` is at most Dobrushin's influence
coefficient. -/
theorem abs_isingHeatBath_sub_le (β : ℝ) (n : ℕ) (η : Config ι) (x y : cube ι n)
    (σ τ : cube ι n → Bool) (h : ∀ z, z ≠ y → σ z = τ z) :
    |(isingHeatBath β n η).up x σ - (isingHeatBath β n η).up x τ| ≤
      MarkovSemigroups.influenceCoeff (isingSpec ι β) x.1 y.1 := by
  have h1 := MarkovSemigroups.tvDist_marginalAtSite_le_influenceCoeff (isingSpec ι β) x.1 y.1
    (glue (cube ι n) σ η) (glue (cube ι n) τ η) fun z hz ↦ by
      by_cases hz' : z ∈ cube ι n
      · rw [glue_mem _ _ hz', glue_mem _ _ hz', h ⟨z, hz'⟩ fun he ↦ hz (congrArg Subtype.val he)]
      · rw [glue_notMem _ _ hz', glue_notMem _ _ hz']
  rw [tvDist_isingSpec] at h1
  refine le_trans (le_of_eq ?_) h1
  simp only [isingHeatBath]
  rw [← sub_div, add_sub_add_left_eq_sub, abs_div, abs_two]

/-- For `β ≥ 0` the rows of the influence matrix in the cube sum to at most `d tanh (2 β)`. -/
theorem sum_influence_cube_le {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (x : cube ι n) :
    ∑ y : cube ι n, MarkovSemigroups.influenceCoeff (isingSpec ι β) x.1 y.1 ≤
      Fintype.card ι * Real.tanh (2 * β) := by
  rw [← IsingPhaseTransition.tsum_isingSpec_influence hβ x.1,
    Finset.sum_coe_sort (cube ι n) fun y ↦ MarkovSemigroups.influenceCoeff (isingSpec ι β) x.1 y]
  refine Summable.sum_le_tsum _ (fun y _ ↦ MarkovSemigroups.influenceCoeff_nonneg _ _ _) ?_
  refine summable_of_ne_finset_zero (s := Finset.univ.image (nbr x.1)) fun y hy ↦ ?_
  exact IsingPhaseTransition.isingSpec_influence_eq_zero β (by simpa using hy)

omit [DecidableEq ι] in
private theorem sum_glue_singleton [DecidableEq ι] (F : Config ι → ℝ) (σ : Config ι) (x : ι → ℤ) :
    ∑ ξ : ({x} : Finset (ι → ℤ)) → Bool, F (glue {x} ξ σ) =
      F (Function.update σ x true) + F (Function.update σ x false) := by
  have h (b : Bool) : glue {x} (fun _ ↦ b) σ = Function.update σ x b := funext fun y ↦ by
    by_cases hy : y = x
    · subst hy
      rw [glue_mem _ _ (Finset.mem_singleton_self y), Function.update_self]
    · rw [glue_notMem _ _ (by simpa using hy), Function.update_of_ne hy]
  rw [← h, ← h, ← Equiv.sum_comp (Equiv.funUnique ({x} : Finset (ι → ℤ)) Bool).symm,
    Fintype.sum_bool]
  rfl

private theorem mean_singleton (β : ℝ) (F : Config ι → ℝ) (σ : Config ι) (x : ι → ℤ) :
    IsingOrder.mean β {x} F σ =
      (1 + Real.tanh (β * field σ x)) / 2 * F (Function.update σ x true) +
        (1 - (1 + Real.tanh (β * field σ x)) / 2) * F (Function.update σ x false) := by
  have h (F : Config ι → ℝ) : IsingOrder.mean β {x} F σ =
      (IsingOrder.weight β {x} (Function.update σ x true) * F (Function.update σ x true) +
        IsingOrder.weight β {x} (Function.update σ x false) * F (Function.update σ x false)) /
      (IsingOrder.weight β {x} (Function.update σ x true) +
        IsingOrder.weight β {x} (Function.update σ x false)) := by
    rw [IsingOrder.mean, IsingOrder.partition,
      sum_glue_singleton fun τ ↦ IsingOrder.weight β {x} τ * F τ,
      sum_glue_singleton (IsingOrder.weight β {x})]
  have h1 := isingSpec_site_prob β σ x
  rw [IsingOrder.isingSpec_condDist,
    IsingOrder.toReal_boxLaw _ _ _ (IsingOrder.measurableSet_spin_eq x true), h] at h1
  rw [← h1, h]
  have h2 := IsingOrder.weight_pos β {x} (Function.update σ x true)
  have h3 := IsingOrder.weight_pos β {x} (Function.update σ x false)
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Function.update_self, ite_true, Pi.one_apply,
    Bool.false_eq_true, ite_false]
  field_simp
  ring

/-- The mean under the law in the cube of side `2 n + 1`. -/
private theorem mean_cubeLaw_boxLaw (β : ℝ) (n : ℕ) (η : Config ι) (f : (cube ι n → Bool) → ℝ) :
    mean (cubeLaw (boxLaw β (cube ι n) η) n) f =
      IsingOrder.mean β (cube ι n) (fun τ ↦ f fun x ↦ τ x) η := by
  rw [mean_cubeLaw, IsingOrder.integral_boxLaw]

/-- **The finite-volume law is invariant under the heat bath.** -/
theorem mean_isingHeatBath_update (β : ℝ) (n : ℕ) (η : Config ι) (x : cube ι n)
    (f : (cube ι n → Bool) → ℝ) :
    mean (cubeLaw (boxLaw β (cube ι n) η) n) ((isingHeatBath β n η).update x f) =
      mean (cubeLaw (boxLaw β (cube ι n) η) n) f := by
  rw [mean_cubeLaw_boxLaw, mean_cubeLaw_boxLaw,
    ← IsingOrder.mean_mean β (Finset.singleton_subset_iff.mpr x.2) fun τ ↦ f fun x ↦ τ x]
  rw [IsingOrder.mean, IsingOrder.mean]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ ↦ congrArg _ ?_
  have hr : (fun y : cube ι n ↦ glue (cube ι n) ξ η y) = ξ := funext fun y ↦ glue_mem _ _ y.2
  have hu (b : Bool) : (fun y : cube ι n ↦ Function.update (glue (cube ι n) ξ η) x.1 b y) =
      Function.update ξ x b := funext fun y ↦ by
    by_cases hy : y = x
    · subst hy; simp
    · rw [Function.update_of_ne hy, Function.update_of_ne fun h ↦ hy (Subtype.ext h)]
      exact glue_mem _ _ y.2
  rw [mean_singleton, hr, hu, hu]
  rfl

/-! ### The circuit -/

private theorem dist_star_le {n : ℕ} {x u : cube ι n} (h : x = u ∨ (boxGraph ι n).Adj x u) :
    dist x.1 u.1 ≤ 1 := by
  rcases h with rfl | ⟨p, hp⟩
  · simp
  · rw [← hp, dist_pi_le_iff zero_le_one]
    intro i
    rw [nbr, IsingContour.shift_apply, Int.dist_eq]
    split_ifs <;> push_cast <;> norm_num

/-- A site of the cube has at most `2 d` neighbours in the cube. -/
theorem degree_boxGraph_le {n : ℕ} [DecidableRel (boxGraph ι n).Adj] (x : cube ι n) :
    (boxGraph ι n).degree x ≤ 2 * Fintype.card ι := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_map (Function.Embedding.subtype _)]
  refine (Finset.card_le_card (t := Finset.univ.image (nbr x.1)) fun y hy ↦ ?_).trans
    (Finset.card_image_le.trans_eq ?_)
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨p, hp⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]

/-- Every layer of a sweep of the Ising heat bath is local with range `2` and has blocks of at most
`2 d + 1` wires. -/
theorem isingHeatBath_sweeps_local (β : ℝ) (n : ℕ) (η : Config ι) (k : ℕ) :
    ∀ L ∈ (isingHeatBath β n η).sweeps (latticeColour ι n) k,
      IsLocalLayer (fun x ↦ x.1) 2 L ∧ L.BlockSizeLE (2 * Fintype.card ι + 1) := by
  classical
  intro L hL
  obtain ⟨a, rfl⟩ := HeatBath.mem_sweeps _ hL
  refine ⟨fun u w h ↦ ?_, HeatBath.colourLayer_blockSizeLE _ degree_boxGraph_le a⟩
  rcases HeatBath.colourLayer_block _ h with rfl | ⟨x, h1, h2⟩
  · simp
  · have h3 := dist_triangle_left u.1 w.1 x.1
    have h4 := dist_star_le h1
    have h5 := dist_star_le h2
    push_cast
    linarith

private theorem exists_sweep_number {c N ε : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hN : 1 ≤ N)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ k : ℕ, k ≠ 0 ∧ (k : ℝ) ≤ Real.log (N / ε) / Real.log (1 / c) + 1 ∧ c ^ k * N ≤ ε := by
  have hN0 : 0 < N := by linarith
  have hx : 0 ≤ Real.log (N / ε) :=
    Real.log_nonneg ((one_le_div hε0).mpr (hε1.trans hN))
  rcases hc0.eq_or_lt with rfl | hc
  · exact ⟨1, one_ne_zero, by simp, by simpa using hε0.le⟩
  have hl : 0 < Real.log (1 / c) := Real.log_pos ((one_lt_div hc).mpr hc1)
  refine ⟨⌊Real.log (N / ε) / Real.log (1 / c)⌋₊ + 1, Nat.succ_ne_zero _, ?_, ?_⟩
  · push_cast
    linarith [Nat.floor_le (div_nonneg hx hl.le)]
  · have h := (Nat.lt_floor_add_one (Real.log (N / ε) / Real.log (1 / c))).le
    rw [div_le_iff₀ hl] at h
    generalize ⌊Real.log (N / ε) / Real.log (1 / c)⌋₊ = m at h ⊢
    rw [← le_div_iff₀ hN0, ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    rw [Real.log_div hN0.ne' hε0.ne', one_div, Real.log_inv] at h
    rw [Real.log_div hε0.ne' hN0.ne']
    push_cast
    linarith

private theorem card_cube_cast (n : ℕ) :
    (Fintype.card (cube ι n) : ℝ) = (2 * n + 1 : ℝ) ^ Fintype.card ι := by
  rw [Fintype.card_coe, card_cube]
  push_cast
  rfl

/-- The law after `k` sweeps in the cube of side `2 N + 1`, seen in a smaller cube, against any law
`p'` close to the finite-volume law there. -/
private theorem ising_sweeps_le {β : ℝ} (hβ : 0 ≤ β) (hc : Fintype.card ι * Real.tanh (2 * β) < 1)
    {n N : ℕ} (η : Config ι) (e : cube ι n ↪ cube ι N) (he : ∀ x, (e x).1 = x.1) {k : ℕ}
    (hk : k ≠ 0) {p' : (cube ι n → Bool) → ℝ} (hp' : IsLaw p') {δ : ℝ}
    (hδ : ∀ g : (cube ι n → Bool) → ℝ, (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) →
      mean (cubeLaw (boxLaw β (cube ι N) η) n) g - mean p' g ≤ δ)
    {X : Matrix (cube ι N → Bool) (cube ι N → Bool) ℂ} (hX : IsDensityOperator X) :
    traceDist (reducedState e (run ((isingHeatBath β N η).sweeps (latticeColour ι N) k) X))
      (diagonalState p') ≤
        (Fintype.card ι * Real.tanh (2 * β)) ^ k * (2 * n + 1 : ℝ) ^ Fintype.card ι + δ := by
  have ht : 0 ≤ Real.tanh (2 * β) := BeliefPropagation.Ising.tanh_nonneg (by linarith)
  rw [← card_cube_cast]
  refine HeatBath.traceDist_sweeps_le _ (abs_isingHeatBath_sub_le β N η)
    (fun _ _ ↦ MarkovSemigroups.influenceCoeff_nonneg _ _ _) (by positivity) hc.le
    (sum_influence_cube_le hβ N) (isStarColouring_latticeColour N) (isLaw_cubeLaw _ N)
    (mean_isingHeatBath_update β N η) hk e hp' (fun g hg0 hg1 ↦ ?_) hX
  refine le_trans (le_of_eq ?_) (hδ g hg0 hg1)
  rw [mean_cubeLaw, mean_cubeLaw]
  simp only [he]

/-- **A heat bath of logarithmic depth prepares the finite-volume Ising law.** Let `β ≥ 0` and
`c = d tanh (2 β) < 1`. For every boundary condition `η`, every cube of side `2 n + 1` and every
`0 < ε ≤ 1` there is a circuit of depth at most
`(2 d + 1) (log ((2 n + 1)ᵈ / ε) / log (1 / c) + 1)`, with layers local of range `2` and blocks of
at most `2 d + 1` wires, that takes every state to within trace distance `ε` of the diagonal state
of the finite-volume law with the spins `η` outside. For `c = 0` the quotient is zero by convention
and one sweep is enough. -/
theorem exists_circuit_boxLaw {β : ℝ} (hβ : 0 ≤ β) (hc : Fintype.card ι * Real.tanh (2 * β) < 1)
    (n : ℕ) (η : Config ι) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Ls : List (WireLayer (cube ι n) Bool),
      (∀ L ∈ Ls, IsLocalLayer (fun x ↦ x.1) 2 L ∧ L.BlockSizeLE (2 * Fintype.card ι + 1)) ∧
      (Ls.length : ℝ) ≤ (2 * Fintype.card ι + 1) *
        (Real.log ((2 * n + 1 : ℝ) ^ Fintype.card ι / ε) /
          Real.log (1 / (Fintype.card ι * Real.tanh (2 * β))) + 1) ∧
      ∀ X, IsDensityOperator X →
        traceDist (run Ls X) (diagonalState (cubeLaw (boxLaw β (cube ι n) η) n)) ≤ ε := by
  have ht : 0 ≤ Real.tanh (2 * β) := BeliefPropagation.Ising.tanh_nonneg (by linarith)
  obtain ⟨k, hk, hk1, hk2⟩ := exists_sweep_number (N := (2 * n + 1 : ℝ) ^ Fintype.card ι)
    (by positivity) hc (one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])) hε0 hε1
  refine ⟨_, isingHeatBath_sweeps_local β n η k, ?_, fun X hX ↦ ?_⟩
  · rw [HeatBath.length_sweeps, ZMod.card]
    push_cast
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hk1 (by positivity)
  · have h := ising_sweeps_le hβ hc η (Function.Embedding.refl _) (fun _ ↦ rfl) hk
      (isLaw_cubeLaw (boxLaw β (cube ι n) η) n) (δ := 0) (fun g _ _ ↦ (sub_self _).le) hX
    rw [reducedState_refl, add_zero] at h
    exact h.trans hk2

/-- At high temperature the finite-volume laws with plus spins outside converge to the symmetric
state in every cube, uniformly over functions with values in `[0, 1]`. -/
private theorem exists_box_close {β : ℝ} (hβ : 0 ≤ β)
    (hc : Fintype.card ι * Real.tanh (2 * β) < 1) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, n ≤ N ∧ ∀ g : (cube ι n → Bool) → ℝ, (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) →
      mean (cubeLaw (boxLaw β (cube ι N) fun _ ↦ true) n) g -
        mean (cubeLaw (IsingPlusState.symState ι β) n) g ≤ δ := by
  have hsym : IsingPlusState.symState ι β = (IsingPlusState.plusState ι β : Measure (Config ι)) :=
    congrArg Subtype.val ((IsingPhaseTransition.isingSpec_existsUnique hβ hc).unique
      (y₁ := ⟨IsingPlusState.symState ι β, inferInstance⟩)
      (IsingPlusState.isGibbsMeasure_symState hβ) (IsingPlusState.isGibbsMeasure_plusState hβ))
  have hlim (ξ : cube ι n → Bool) : Filter.Tendsto
      (fun N ↦ cubeLaw (boxLaw β (cube ι N) fun _ ↦ true) n ξ) Filter.atTop
        (nhds (cubeLaw (IsingPlusState.symState ι β) n ξ)) := by
    have hm (μ : Measure (Config ι)) [IsProbabilityMeasure μ] : cubeLaw μ n ξ =
        ∫ τ, (if (fun x : cube ι n ↦ τ x) = ξ then 1 else 0 : ℝ) ∂μ := by
      rw [← mean_cubeLaw μ n fun ζ ↦ if ζ = ξ then 1 else 0]
      simp [mean]
    have hcont : Continuous fun τ : Config ι ↦
        (if (fun x : cube ι n ↦ τ x) = ξ then 1 else 0 : ℝ) :=
      (continuous_of_discreteTopology (f := fun ζ : cube ι n → Bool ↦
        (if ζ = ξ then 1 else 0 : ℝ))).comp (continuous_pi fun x ↦ continuous_apply x.1)
    have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      (IsingPlusState.tendsto_plusState (ι := ι) hβ)
        (BoundedContinuousFunction.mkOfCompact ⟨_, hcont⟩)
    rw [hsym, hm]
    exact h.congr fun N ↦ (hm (boxLaw β (cube ι N) fun _ ↦ true)).symm
  have hsum : Filter.Tendsto (fun N ↦ ∑ ξ, |cubeLaw (boxLaw β (cube ι N) fun _ ↦ true) n ξ -
      cubeLaw (IsingPlusState.symState ι β) n ξ|) Filter.atTop (nhds 0) := by
    have h := tendsto_finsetSum Finset.univ fun ξ (_ : ξ ∈ Finset.univ) ↦
      ((hlim ξ).sub_const (cubeLaw (IsingPlusState.symState ι β) n ξ)).abs
    simpa using h
  obtain ⟨N, hN, hnN⟩ := ((hsum.eventually (gt_mem_nhds hδ)).and
    (Filter.eventually_ge_atTop n)).exists
  refine ⟨N, hnN, fun g hg0 hg1 ↦ le_trans ?_ hN.le⟩
  rw [mean, mean, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ξ _ ↦ ?_
  rw [← sub_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_of_nonneg (hg0 ξ)]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg1 ξ)

/-- **A circuit of logarithmic depth prepares the symmetric Ising state at high temperature.** Let
`β ≥ 0` and `c = d tanh (2 β) < 1`. The target is the law in the cube of side `2 n + 1` of the
symmetric infinite-volume state, the target of `IsingCircuitDepth.side_le_depth_symState`. For every
`0 < ε ≤ 1` there is a circuit on the sites of a larger cube, with layers local of range `2` and
blocks of at most `2 d + 1` wires, whose output in the smaller cube is within `ε` of the target for
every input. Its depth is at most `(2 d + 1) (log (2 (2 n + 1)ᵈ / ε) / log (1 / c) + 1)`. The bound
on the depth does not involve the larger cube, whose side is not estimated here. -/
theorem exists_circuit_symState {β : ℝ} (hβ : 0 ≤ β) (hc : Fintype.card ι * Real.tanh (2 * β) < 1)
    (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (N : ℕ) (e : cube ι n ↪ cube ι N) (Ls : List (WireLayer (cube ι N) Bool)),
      (∀ x, (e x).1 = x.1) ∧
      (∀ L ∈ Ls, IsLocalLayer (fun x ↦ x.1) 2 L ∧ L.BlockSizeLE (2 * Fintype.card ι + 1)) ∧
      (Ls.length : ℝ) ≤ (2 * Fintype.card ι + 1) *
        (Real.log (2 * (2 * n + 1 : ℝ) ^ Fintype.card ι / ε) /
          Real.log (1 / (Fintype.card ι * Real.tanh (2 * β))) + 1) ∧
      ∀ X, IsDensityOperator X → traceDist (reducedState e (run Ls X))
        (diagonalState (cubeLaw (IsingPlusState.symState ι β) n)) ≤ ε := by
  have ht : 0 ≤ Real.tanh (2 * β) := BeliefPropagation.Ising.tanh_nonneg (by linarith)
  have hL : (1 : ℝ) ≤ (2 * n + 1 : ℝ) ^ Fintype.card ι :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  obtain ⟨k, hk, hk1, hk2⟩ := exists_sweep_number (N := 2 * (2 * n + 1 : ℝ) ^ Fintype.card ι)
    (by positivity) hc (by linarith) hε0 hε1
  obtain ⟨N, hnN, hN⟩ := exists_box_close hβ hc n (half_pos hε0)
  have hsub : cube ι n ⊆ cube ι N := by
    have h : (n : ℤ) ≤ N := Int.ofNat_le.mpr hnN
    exact Finset.Icc_subset_Icc (fun _ ↦ neg_le_neg h) fun _ ↦ h
  refine ⟨N, ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun x y h ↦
      Subtype.ext (congrArg (fun z : cube ι N ↦ z.1) h)⟩, _,
    fun _ ↦ rfl, isingHeatBath_sweeps_local β N (fun _ ↦ true) k, ?_, fun X hX ↦ ?_⟩
  · rw [HeatBath.length_sweeps, ZMod.card]
    push_cast
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hk1 (by positivity)
  · refine (ising_sweeps_le hβ hc (fun _ ↦ true) _ (fun _ ↦ rfl) hk (isLaw_cubeLaw _ n) hN
      hX).trans ?_
    linarith

/-- **One target, two depths.** The target is the law in the cube of side `L = 2 n + 1` of the
symmetric state of the Ising model on `ℤᵈ`, `d ≥ 2`, and the layers are local with range `2`.

* If `β ≥ 0` and `c = d tanh (2 β) < 1`, a circuit of depth at most
  `(2 d + 1) (log (2 Lᵈ / ε) / log (1 / c) + 1)` prepares it up to `ε`, for every `0 < ε ≤ 1`.
* If `β` is above the critical value, the spontaneous magnetisation `m` is positive, and every
  circuit with a product input that prepares it up to `m² / 4` has depth at least
  `(L (m⁴ / 32) ^ (1 / d) - 1) / 8`.

Between the two windows nothing is claimed. -/
theorem ising_depth_high_low {d : ℕ} (hd : 2 ≤ d) :
    (∀ β : ℝ, 0 ≤ β → d * Real.tanh (2 * β) < 1 → ∀ (n : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ (N : ℕ) (e : cube (Fin d) n ↪ cube (Fin d) N) (Ls : List (WireLayer (cube (Fin d) N) Bool)),
        (∀ x, (e x).1 = x.1) ∧ (∀ L ∈ Ls, IsLocalLayer (fun x ↦ x.1) 2 L) ∧
        (Ls.length : ℝ) ≤ (2 * d + 1) * (Real.log (2 * (2 * n + 1 : ℝ) ^ d / ε) /
          Real.log (1 / (d * Real.tanh (2 * β))) + 1) ∧
        ∀ ρ : cube (Fin d) N → Matrix Bool Bool ℂ, (∀ v, IsDensityOperator (ρ v)) →
          traceDist (reducedState e (run Ls (tensor ρ)))
            (diagonalState (cubeLaw (IsingPlusState.symState (Fin d) β) n)) ≤ ε) ∧
    ∀ β : ℝ, IsingCritical.criticalBeta (Fin d) < β → 0 < IsingCritical.spontMag (Fin d) β ∧
      ∀ (n N : ℕ) (e : cube (Fin d) n ↪ cube (Fin d) N)
        (Ls : List (WireLayer (cube (Fin d) N) Bool)),
        (∀ x, (e x).1 = x.1) → (∀ L ∈ Ls, IsLocalLayer (fun x ↦ x.1) 2 L) →
        ∀ ρ : cube (Fin d) N → Matrix Bool Bool ℂ, (∀ v, IsDensityOperator (ρ v)) →
          traceDist (reducedState e (run Ls (tensor ρ)))
            (diagonalState (cubeLaw (IsingPlusState.symState (Fin d) β) n)) ≤
              IsingCritical.spontMag (Fin d) β ^ 2 / 4 →
          ((2 * n + 1) * (IsingCritical.spontMag (Fin d) β ^ 4 / 32) ^ (d : ℝ)⁻¹ - 1) / 8 ≤
            Ls.length := by
  refine ⟨fun β hβ hc n ε h0 h1 ↦ ?_, fun β h ↦ ?_⟩
  · obtain ⟨N, e, Ls, he, hL, hD, hX⟩ := exists_circuit_symState (ι := Fin d) hβ
      (by rwa [Fintype.card_fin]) n h0 h1
    rw [Fintype.card_fin] at hD
    exact ⟨N, e, Ls, he, fun L h ↦ (hL L h).1, hD, fun ρ hρ ↦ hX _ (tensor_density ρ hρ)⟩
  · obtain ⟨hm, h1⟩ := ising_depth_of_criticalBeta_lt hd h
    refine ⟨hm, fun n N e Ls he hL ρ hρ hδ ↦ ?_⟩
    have h2 := (h1 n _ ρ hρ Ls e hδ).2 (fun x ↦ x.1) 2 hL he
    norm_num at h2 ⊢
    exact h2

/-- The hypotheses of `exists_circuit_symState` hold for instance for `d = 2`, `β = 1 / 4` and
`ε = 1 / 100`, in every square. -/
example (n : ℕ) : (Fintype.card (Fin 2) : ℝ) * Real.tanh (2 * (1 / 4)) < 1 ∧
    ∃ (N : ℕ) (e : cube (Fin 2) n ↪ cube (Fin 2) N) (Ls : List (WireLayer (cube (Fin 2) N) Bool)),
      ∀ X, IsDensityOperator X → traceDist (reducedState e (run Ls X))
        (diagonalState (cubeLaw (IsingPlusState.symState (Fin 2) (1 / 4)) n)) ≤ 1 / 100 := by
  have h : (Fintype.card (Fin 2) : ℝ) * Real.tanh (2 * (1 / 4)) < 1 := by
    rw [Fintype.card_fin]
    exact IsingPhaseTransition.mul_tanh_lt_one two_pos (by norm_num)
  obtain ⟨N, e, Ls, -, -, -, h1⟩ := exists_circuit_symState (ι := Fin 2) (by norm_num) h n
    (ε := 1 / 100) (by norm_num) (by norm_num)
  exact ⟨h, N, e, Ls, h1⟩

end Lattice

end SKEFTHawking.QuantumNetwork.HeatBathCircuit
