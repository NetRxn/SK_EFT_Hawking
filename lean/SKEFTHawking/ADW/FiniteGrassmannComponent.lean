import SKEFTHawking.ADW.FiniteGrassmannAxisExchange
import SKEFTHawking.ADW.FiniteGrassmannLinkSymmetry

/-!
# Component selection in the pure cosmological reference

A cut constant across each used link selects a union of occupied components.
Scale all eight generators of one colour inside the cut by a primitive eighth root.
Each selected use gains one factor. Exchanging chiralities on both colours cancels
the fourth power at a cosmological vertex and preserves the metric contraction.
The two factors per metric detect the count modulo four.
-/

open Matrix MeasureTheory
open scoped SKEFTHawking.ADW.FiniteGrassmannEvaluation IsMulCommutative
namespace SKEFTHawking.ADW.FiniteGrassmannComponent
open FiniteGrassmannCoframe FiniteGrassmannSourceAuxiliary FiniteGrassmannDiracBerezin
open FiniteGrassmannEvaluation FiniteGrassmannLinkSymmetry SimplicialSelection
noncomputable section

variable {L : Torus}

def exchange : Equiv.Perm (Fin 4) := Equiv.ofBijective ![2,3,0,1] (by decide)
def spin (b : Bool) : Equiv.Perm (Fin 4) := if b then exchange else Equiv.refl _
def parity (i : Fin 4) : ℂ := if i = 3 then 1 else -1

theorem parity_sq (i : Fin 4) : parity i * parity i = 1 := by
  unfold parity
  split <;> simp

theorem parity_vertex (i j k l : Fin 4) (h : epsilon4 i j k l ≠ 0) :
    parity i * parity j * parity k * parity l = -1 := by
  have hd : ¬(i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) :=
    fun e ↦ h (epsilon4_repeated i j k l e)
  simp only [parity]
  split_ifs <;> norm_num <;> omega

theorem dirac_swap (u : Spin4) :
    (dirac u.swap).submatrix exchange exchange = dirac u := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem gamma_swap (i : Fin 4) :
    (gamma i).submatrix exchange exchange = parity i • gamma i := by
  have hq : (q i)ᴴ = parity i • q i := by
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      norm_num [q, parity, σ_x, σ_y, σ_z, Matrix.conjTranspose_apply, Matrix.one_apply]
  have hq' : q i = parity i • (q i)ᴴ := by
    rw [hq, smul_smul, parity_sq, one_smul]
  have he (a : Fin 2 ⊕ Fin 2) :
      exchange (diracIndex a) = diracIndex (a.swap) := by
    cases a with
    | inl j => fin_cases j <;> rfl
    | inr j => fin_cases j <;> rfl
  ext j k
  obtain ⟨j,rfl⟩ := diracIndex.surjective j
  obtain ⟨k,rfl⟩ := diracIndex.surjective k
  simp only [submatrix_apply, he, Matrix.smul_apply, gamma, reindex_apply,
    Equiv.symm_apply_apply]
  cases j <;> cases k <;> simp only [Sum.swap_inl, Sum.swap_inr,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.zero_apply, smul_zero]
  · exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A _ _) hq
  · exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A _ _) hq'


def swapLinks (s : Site L → Bool) (U : Links L) : Links L :=
  fun x μ ↦ if s x then (U x μ).swap else U x μ

theorem swap_preserves (s : Site L → Bool) :
    MeasurePreserving (swapLinks s) (linkHaar L) (linkHaar L) := by
  unfold linkHaar swapLinks
  refine measurePreserving_pi (f := fun x V μ ↦ if s x then (V μ).swap else V μ)
    (fun _ : Site L ↦ Measure.pi (fun _ : Fin 4 ↦ spin4Haar))
    (fun _ : Site L ↦ Measure.pi (fun _ : Fin 4 ↦ spin4Haar)) fun x ↦ ?_
  refine measurePreserving_pi (f := fun _ u ↦ if s x then u.swap else u)
    (fun _ : Fin 4 ↦ spin4Haar) (fun _ : Fin 4 ↦ spin4Haar) fun μ ↦ ?_
  cases s x
  · exact MeasurePreserving.id _
  · exact Measure.measurePreserving_swap

def scale (s c : Site L → Bool) (z : ℂ) (x : Site L) : ℂ :=
  if s x && c x then z else 1

def onGen (s c : Site L → Bool) (z : ℂ) : Coordinate L →ₗ[ℂ] Coordinate L :=
  (Pi.basisFun ℂ (Gen L)).constr ℂ fun (x,a) ↦
    scale s c z x • Pi.basisFun ℂ (Gen L) (x, Sum.map (spin (s x)) (spin (s x)) a)

def act (s c : Site L → Bool) (z : ℂ) : Grassmann L →ₐ[ℂ] Grassmann L :=
  ExteriorAlgebra.map (onGen s c z)

variable (s c : Site L → Bool) (z : ℂ)

theorem act_pair (x y : Site L) (i j : Fin 4) :
    act s c z (pair L (x,.inr i) (y,.inl j)) =
      (scale s c z x * scale s c z y) •
        pair L (x,.inr (spin (s x) i)) (y,.inl (spin (s y) j)) := by
  simp only [pair, act, map_mul, theta, ExteriorAlgebra.map_apply_ι, onGen,
    Module.Basis.constr_basis, map_smul, Sum.map_inl, Sum.map_inr,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm]

theorem act_diag (x : Site L) (i : Fin 4) :
    act s c z ((bilinearAlgebra L).val (diagPair L x i)) =
      (scale s c z x * scale s c z x) •
        (bilinearAlgebra L).val (diagPair L x (spin (s x) i)) :=
  act_pair s c z x x i i

theorem act_local (hz : z ^ 8 = 1) (x : Site L) :
    act s c z ((List.ofFn fun i : Fin 8 ↦ theta L (x,localSourceOrder i)).prod) =
      (List.ofFn fun i : Fin 8 ↦ theta L (x,localSourceOrder i)).prod := by
  have h : (List.ofFn fun i : Fin 8 ↦ theta L (x,localSourceOrder i)).prod =
      (bilinearAlgebra L).val (∏ i, diagPair L x i) := by
    rw [local_diagonal_source]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ Subtype.ext (rowFactor_basis L (x,i))
  rw [h]
  conv_rhs => rw [← Equiv.prod_comp (spin (s x)) (diagPair L x)]
  have hs : scale s c z x ^ 8 = 1 := by unfold scale; split <;> simp [hz]
  simp only [← List.prod_ofFn, map_mul, List.ofFn_succ,
    List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, act_diag,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  have he : ∀ a : ℂ, a * a * (a * a) * (a * a) * (a * a) = a ^ 8 := by intro a; ring
  rw [he, hs, one_smul]

theorem act_berezin (hz : z ^ 8 = 1) (X : Grassmann L) :
    berezin L (act s c z X) = berezin L X := by
  apply berezin_of_top L (onGen s c z)
  rw [source_top_sites, map_list_prod, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  exact act_local s c z hz _

theorem act_bilinear (x y : Site L) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    act s c z (bilinear L x y A) = (scale s c z x * scale s c z y) •
      bilinear L x y (A.submatrix (spin (s x)) (spin (s y))) := by
  have inv (b : Bool) (i : Fin 4) : spin b (spin b i) = i := by
    cases b <;> fin_cases i <;> rfl
  unfold bilinear
  simp only [map_sum, map_smul, act_pair, Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp (spin (s x))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [← Equiv.sum_comp (spin (s y))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [submatrix_apply, inv]
  exact smul_comm _ _ _

def other (u : Use L) : Site L :=
  if u.fwd then forward L u.site u.axis else backward L u.site u.axis

def ClosedOn (w : List (Use L)) : Prop :=
  ∀ u ∈ w, s (other u) = s u.site

def Bipartite (L : Torus) (b : Site L → Bool) : Prop :=
  ∀ x μ, b (forward L x μ) = !b x

def factor (b : Bool) (i : Fin 4) : ℂ := if b then z * parity i else 1

theorem bilinear_scale (x y : Site L) (a : ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    bilinear L x y (a • A) = a • bilinear L x y A := by
  simp [bilinear, Finset.smul_sum, smul_smul]

theorem left_swap (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    (A * B).submatrix exchange exchange =
      A.submatrix exchange exchange * B.submatrix exchange exchange :=
  (Matrix.submatrix_mul_equiv A B exchange exchange exchange).symm

theorem dagger_swap (u : Spin4) :
    (dirac u.swap)ᴴ.submatrix exchange exchange = (dirac u)ᴴ := by
  rw [← Matrix.conjTranspose_submatrix, dirac_swap]

theorem act_use (hc : Bipartite L c) (U : Links L) (u : Use L)
    (hs : s (other u) = s u.site) :
    act s c z (u.value (swapLinks s U)) = factor z (s u.site) u.index • u.value U := by
  have hb (x : Site L) (μ : Fin 4) : c (backward L x μ) = !c x := by
    have h := hc (backward L x μ) μ
    rw [forward_backward] at h
    simpa only [Bool.not_not] using (congrArg Bool.not h).symm
  obtain ⟨x, μ, i, d⟩ := u
  cases d <;> simp only [other, Use.value, Bool.false_eq_true, ↓reduceIte] at hs ⊢ <;>
    simp only [forwardPart, backwardPart, map_smul, map_sub, act_bilinear,
      scale, swapLinks, hs, hb, hc _ _, factor, spin] <;>
    cases hx : s x <;> cases hy : c x <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, one_smul,
      Equiv.coe_refl, submatrix_id_id, left_swap,
      dagger_swap, dirac_swap, gamma_swap, Matrix.smul_mul,
      Matrix.mul_smul, bilinear_scale, ← smul_sub, smul_smul] <;>
    congr 1 <;> ring

def density (w : List (Use L)) (U : Links L) : ℂ :=
  berezin L ((w.map (Use.value U)).prod)

def phase (w : List (Use L)) : ℂ :=
  (w.map fun u ↦ factor z (s u.site) u.index).prod

theorem act_word (hc : Bipartite L c) (U : Links L) (w : List (Use L))
    (hs : ClosedOn s w) :
    act s c z ((w.map (Use.value (swapLinks s U))).prod) =
      phase s z w • (w.map (Use.value U)).prod := by
  induction w with
  | nil => simp [phase]
  | cons u w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, act_use s c z hc U u (hs u (by simp)),
      ih (fun v hv ↦ hs v (List.mem_cons_of_mem _ hv))]
    simp only [phase, List.map_cons, List.prod_cons, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm]

theorem integral_phase (f : Links L → ℂ) (hf : Integrable f (linkHaar L)) (a : ℂ)
    (ha : ∀ U, f (swapLinks s U) = a * f U)
    (hn : (∫ U, f U ∂linkHaar L) ≠ 0) : a = 1 := by
  have hp := swap_preserves s
  have hm := hf.aestronglyMeasurable
  rw [← hp.map_eq] at hm
  have he : (∫ U, f (swapLinks s U) ∂linkHaar L) = ∫ U, f U ∂linkHaar L := by
    rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq]
  simp only [ha, integral_const_mul] at he
  exact mul_right_cancel₀ hn (he.trans (one_mul _).symm)

/-- Each metric supplies two uses at the same site and internal index. Each determinant
vertex supplies four uses in axis order with nonzero alternating coefficient. -/
inductive Blocks (L : Torus) : List (Use L) → List (Site L) → List (Site L) → Prop
  | nil : Blocks L [] [] []
  | metric {w m v} (x : Site L) (μ ν i : Fin 4) (a b : Bool) (h : Blocks L w m v) :
      Blocks L (⟨x,μ,i,a⟩ :: ⟨x,ν,i,b⟩ :: w) (x :: m) v
  | vertex {w m v} (x : Site L) (i j k l : Fin 4) (a b d e : Bool)
      (he : epsilon4 i j k l ≠ 0) (h : Blocks L w m v) :
      Blocks L (⟨x,0,i,a⟩ :: ⟨x,1,j,b⟩ :: ⟨x,2,k,d⟩ :: ⟨x,3,l,e⟩ :: w) m (x :: v)

variable {w : List (Use L)} {m v : List (Site L)}

theorem block_phase (h : Blocks L w m v) :
    phase s z w = (z ^ 2) ^ (m.countP s) * (-(z ^ 4)) ^ (v.countP s) := by
  induction h with
  | nil => simp [phase]
  | metric x μ ν i a b _ ih =>
    unfold phase factor at *
    cases hx : s x <;>
      simp only [List.map_cons, List.prod_cons, ih, List.countP_cons, hx,
        Bool.false_eq_true, ↓reduceIte, one_mul, Nat.add_zero, pow_succ]
    have e (a b : ℂ) :
        z * parity i * (z * parity i * (a * b)) = a * z ^ 2 * b := by
      linear_combination z ^ 2 * a * b * parity_sq i
    exact e _ _
  | vertex x i j k l a b d e he _ ih =>
    unfold phase factor at *
    have hp := parity_vertex i j k l he
    cases hx : s x <;>
      simp only [List.map_cons, List.prod_cons, ih, List.countP_cons, hx,
        Bool.false_eq_true, ↓reduceIte, one_mul, Nat.add_zero, pow_succ]
    have e' (p q : ℂ) :
        z * parity i * (z * parity j * (z * parity k * (z * parity l * (p * q)))) =
          p * (q * -(z ^ 4)) := by
      linear_combination z ^ 4 * p * q * hp
    exact e' _ _

def weight (w : List (Use L)) : ℂ := ∫ U, density w U ∂linkHaar L

theorem degree (h : Blocks L w m v) (hn : weight w ≠ 0) :
    4 * volume L = 4 * v.length + 2 * m.length := by
  have hw : w.length = 4 * v.length + 2 * m.length := by
    clear hn
    induction h <;> simp only [List.length_cons, List.length_nil] <;> omega
  by_contra he
  apply hn
  have hd (U : Links L) : density w U = 0 := by
    refine berezin_grade_zero L (list_product_grade L _ ?_) (by rw [List.length_map]; omega)
    intro a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    unfold Use.value
    split <;> exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (bilinear_grade L _ _ _) (bilinear_grade L _ _ _))
  simp [weight, hd]

include c in
theorem reflection (hc : Bipartite L c) (hs : ClosedOn s w) (h : Blocks L w m v)
    (hn : weight w ≠ 0) : Even (v.countP s) := by
  have ha := integral_phase s (density w) (word_integrable w) (phase s 1 w) (by
    intro U
    unfold density
    rw [← act_berezin s c 1 (one_pow 8), act_word s c 1 hc U w hs, map_smul, smul_eq_mul]) hn
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp
  simpa [block_phase s 1 h] using ha

include c in
theorem selection (hc : Bipartite L c) (hs : ClosedOn s w) (h : Blocks L w m v)
    (hn : weight w ≠ 0) : 4 ∣ m.countP s := by
  obtain ⟨t, hz⟩ : ∃ t : ℂ, IsPrimitiveRoot t 8 :=
    ⟨_, Complex.isPrimitiveRoot_exp 8 (by decide)⟩
  have ht : IsPrimitiveRoot (t ^ 2) 4 := hz.pow (by decide) (by decide)
  have hu : IsPrimitiveRoot (t ^ 4) 2 := hz.pow (by decide) (by decide)
  apply ht.dvd_of_pow_eq_one
  have ha := integral_phase s (density w) (word_integrable w) (phase s t w) (by
    intro U
    unfold density
    rw [← act_berezin s c t hz.pow_eq_one, act_word s c t hc U w hs, map_smul, smul_eq_mul]) hn
  simpa [block_phase s t h, hu.eq_neg_one_of_two_right] using ha

/-- The equivalence closure forgets orientation and includes paths of length zero. -/
def Joined (w : List (Use L)) : Site L → Site L → Prop :=
  Relation.EqvGen (fun x y ↦ ∃ u ∈ w, u.site = x ∧ other u = y)

open Classical in
def component (w : List (Use L)) (x : Site L) (y : Site L) : Bool :=
  decide (Joined w x y)

theorem closed_component (w : List (Use L)) (x : Site L) :
    ClosedOn (component w x) w := by
  intro u hu
  have he : Joined w u.site (other u) := Relation.EqvGen.rel _ _ ⟨u,hu,rfl,rfl⟩
  have hi : Joined w x (other u) ↔ Joined w x u.site :=
    ⟨fun h ↦ Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ he),
     fun h ↦ Relation.EqvGen.trans _ _ _ h he⟩
  simp [component, hi]

def colour (h : ∀ μ, 2 ∣ L.extent μ) (x : Site L) : Bool :=
  decide ((∑ μ, ZMod.castHom (h μ) (ZMod 2) (x μ)) = 0)

theorem even_bipartite (h : ∀ μ, 2 ∣ L.extent μ) : Bipartite L (colour h) := by
  intro x μ
  have he : (∑ ν, ZMod.castHom (h ν) (ZMod 2) ((Pi.single μ 1 : Site L) ν)) = 1 := by
    rw [Finset.sum_eq_single μ]
    · rw [Pi.single_eq_same, map_one]
    · intro ν _ hn
      simp [Pi.single_eq_of_ne hn]
    · simp
  have flip : ∀ r : ZMod 2, decide (r + 1 = 0) = !decide (r = 0) := by decide
  simp only [colour, forward, Pi.add_apply, map_add, Finset.sum_add_distrib, he, flip]

theorem component_four_dvd (hL : ∀ μ, 2 ∣ L.extent μ) (h : Blocks L w m v)
    (hn : weight w ≠ 0) (x : Site L) : 4 ∣ m.countP (component w x) :=
  selection _ _ (even_bipartite hL) (closed_component w x) h hn

theorem four_together (hL : ∀ μ, 2 ∣ L.extent μ) (x y p q : Site L)
    (h : Blocks L w [x,y,p,q] v) (hn : weight w ≠ 0) :
    Joined w x y ∧ Joined w x p ∧ Joined w x q := by
  have hd := component_four_dvd hL h hn x
  have hx : Joined w x x := Relation.EqvGen.refl _
  classical
  by_cases hy : Joined w x y <;> by_cases hp : Joined w x p <;>
    by_cases hq : Joined w x q <;> simp [component, hx, hy, hp, hq] at hd ⊢

theorem two_zero (hL : ∀ μ, 2 ∣ L.extent μ) (x y : Site L)
    (h : Blocks L w [x,y] v) : weight w = 0 := by
  by_contra hn
  have hd := selection (fun _ ↦ true) _ (even_bipartite hL) (fun _ _ ↦ rfl) h hn
  norm_num [List.countP_cons] at hd

theorem split_two_two_zero (hL : ∀ μ, 2 ∣ L.extent μ)
    (hs : ClosedOn s w) (h : Blocks L w m v) (_hm : m.length = 4) (ht : m.countP s = 2) :
    weight w = 0 := by
  by_contra hn
  have hd := selection s _ (even_bipartite hL) hs h hn
  rw [ht] at hd
  exact (by decide : ¬4 ∣ 2) hd

/-- A periodic loop of length one cannot support the sublattice step. -/
theorem one_site_obstruction (b : Site oneSite → Bool) : ¬Bipartite oneSite b := by
  intro h
  have he : forward oneSite 0 0 = 0 := by
    funext μ
    exact Subsingleton.elim (α := ZMod 1) _ _
  have hh := h 0 0
  rw [he] at hh
  cases hb : b 0 <;> simp [hb] at hh

/-! ## Finite expansion before integration -/

abbrev Insertion (L : Torus) := Site L × Fin 4 × Fin 4 × Fin 4

/-- Keep both spacetime axes and the contracted internal index through the expansion. -/
inductive Tagged (L : Torus) : List (Use L) → List (Insertion L) → List (Site L) → Prop
  | nil : Tagged L [] [] []
  | metric {w t v} (x : Site L) (μ ν i : Fin 4) (a b : Bool) (h : Tagged L w t v) :
      Tagged L (⟨x,μ,i,a⟩ :: ⟨x,ν,i,b⟩ :: w) ((x,μ,ν,i) :: t) v
  | vertex {w t v} (x : Site L) (i j k l : Fin 4) (a b d e : Bool)
      (he : epsilon4 i j k l ≠ 0) (h : Tagged L w t v) :
      Tagged L (⟨x,0,i,a⟩ :: ⟨x,1,j,b⟩ :: ⟨x,2,k,d⟩ :: ⟨x,3,l,e⟩ :: w) t (x :: v)

variable {t r : List (Insertion L)}

theorem Tagged.blocks (h : Tagged L w t v) : Blocks L w (t.map Prod.fst) v := by
  induction h with
  | nil => exact .nil
  | metric _ _ _ _ _ _ _ ih => exact .metric _ _ _ _ _ _ ih
  | vertex _ _ _ _ _ _ _ _ _ he _ ih => exact .vertex _ _ _ _ _ _ _ _ _ he ih

/-- Finite linear combinations with coefficients independent of the links. -/
inductive Expansion (t : List (Insertion L)) : (Links L → Grassmann L) → Prop
  | basic {w : List (Use L)} {v : List (Site L)} (h : Tagged L w t v) :
      Expansion t (fun U ↦ (w.map (Use.value U)).prod)
  | zero : Expansion t (fun _ ↦ 0)
  | add {f g} (hf : Expansion t f) (hg : Expansion t g) :
      Expansion t (fun U ↦ f U + g U)
  | smul (a : ℂ) {f} (hf : Expansion t f) : Expansion t (fun U ↦ a • f U)

theorem tagged_append {w' t' v'} (h : Tagged L w t v) (h' : Tagged L w' t' v') :
    Tagged L (w ++ w') (t ++ t') (v ++ v') := by
  induction h with
  | nil => exact h'
  | metric _ _ _ _ _ _ _ ih => exact .metric _ _ _ _ _ _ ih
  | vertex _ _ _ _ _ _ _ _ _ he _ ih => exact .vertex _ _ _ _ _ _ _ _ _ he ih

variable {f g : Links L → Grassmann L}

theorem Expansion.mul (hf : Expansion t f) (hg : Expansion r g) :
    Expansion (t ++ r) (fun U ↦ f U * g U) := by
  induction hf with
  | zero => simp only [zero_mul]; exact .zero
  | add _ _ ih ij => simp only [add_mul]; exact .add ih ij
  | smul a _ ih => simp only [smul_mul_assoc]; exact .smul a ih
  | @basic w v h =>
    induction hg with
    | zero => simp only [mul_zero]; exact .zero
    | add _ _ ih ij => simp only [mul_add]; exact .add ih ij
    | smul a _ ih => simp only [mul_smul_comm]; exact .smul a ih
    | basic h' =>
      simpa only [List.map_append, List.prod_append] using
        Expansion.basic (tagged_append h h')

theorem expansion_sum {ι : Type} (u : Finset ι) (F : ι → Links L → Grassmann L)
    (h : ∀ i, Expansion t (F i)) : Expansion t (fun U ↦ ∑ i ∈ u, F i U) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact .add (h a) ih

theorem expansion_one : Expansion ([] : List (Insertion L)) (fun _ ↦ 1) := by
  simpa only [List.map_nil, List.prod_nil] using Expansion.basic (Tagged.nil (L := L))

theorem Expansion.pow (hf : Expansion [] f) (k : ℕ) :
    Expansion [] (fun U ↦ f U ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact expansion_one
  | succ k ih => simp only [pow_succ]; exact ih.mul hf

theorem metric_block (x : Site L) (μ ν i : Fin 4) :
    Expansion [(x,μ,ν,i)] (fun U ↦ coframe L U x μ i * coframe L U x ν i) := by
  have h (a b : Bool) := Expansion.basic (Tagged.metric x μ ν i a b .nil)
  simp only [coframe_eq_parts, add_mul]
  simp only [mul_add]
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Use.value, Bool.false_eq_true, ↓reduceIte] using
    Expansion.add (.add (h true true) (h true false)) (.add (h false true) (h false false))

theorem vertex_block (x : Site L) (i j k l : Fin 4) (he : epsilon4 i j k l ≠ 0) :
    Expansion [] (fun U ↦ coframe L U x 0 i * coframe L U x 1 j *
      coframe L U x 2 k * coframe L U x 3 l) := by
  have h (a b d e : Bool) :=
    Expansion.basic (Tagged.vertex x i j k l a b d e he .nil)
  have h₁ (a b d : Bool) := Expansion.add (h a b d true) (h a b d false)
  have h₂ (a b : Bool) := Expansion.add (h₁ a b true) (h₁ a b false)
  have h₃ (a : Bool) := Expansion.add (h₂ a true) (h₂ a false)
  have H := Expansion.add (h₃ true) (h₃ false)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, Use.value, Bool.false_eq_true, ↓reduceIte, ← mul_add, ← add_mul] at H
  simpa only [coframe_eq_parts, mul_assoc] using H

theorem expansion_site (x : Site L) (a : ℂ) :
    Expansion [] (fun U ↦ (bilinearAlgebra L).val
      (MvPolynomial.aeval (localCoframe L U x) (cosmological a))) := by
  have hcoe (U : Links L) (μ i : Fin 4) :
      (bilinearAlgebra L).val (localCoframe L U x (μ,i)) = coframe L U x μ i := rfl
  simp only [cosmological_evaluation, map_sum, map_mul, (bilinearAlgebra L).val.commutes, hcoe]
  refine expansion_sum _ _ fun i ↦ expansion_sum _ _ fun j ↦
    expansion_sum _ _ fun k ↦ expansion_sum _ _ fun l ↦ ?_
  by_cases he : epsilon4 i j k l = 0
  · simp only [he, mul_zero, map_zero, zero_mul]; exact .zero
  · simpa only [Algebra.smul_def, map_mul] using
      (Expansion.smul (a * epsilon4 i j k l) (vertex_block x i j k l he))

theorem expansion_source (a : ℂ) :
    Expansion ([] : List (Insertion L)) (fun U ↦ sourceWordExp L U (fun _ ↦ cosmological a)) := by
  unfold sourceWordExp nilExp
  refine expansion_sum _ _ fun k ↦ .smul _ ?_
  exact (expansion_sum Finset.univ _ (fun x : Site L ↦ expansion_site x a)).pow k

theorem Expansion.integrable (hf : Expansion t f) :
    Integrable (fun U ↦ berezin L (f U)) (linkHaar L) := by
  induction hf with
  | basic h => exact word_integrable _
  | zero => simp
  | add _ _ ih ij => simp only [map_add]; exact ih.add ij
  | smul a _ ih => simp only [map_smul]; exact ih.smul a

theorem Expansion.vanish (hf : Expansion t f)
    (hz : ∀ w v, Tagged L w t v → weight w = 0) :
    (∫ U, berezin L (f U) ∂linkHaar L) = 0 := by
  induction hf with
  | basic h => exact hz _ _ h
  | zero => simp
  | add hf hg ih ij =>
    simp only [map_add, integral_add hf.integrable hg.integrable, ih, ij, add_zero]
  | smul a _ ih => simp only [map_smul, integral_smul, ih, smul_zero]

def pairs : List (Insertion L) → List (Auxiliary L)
  | [] => []
  | (x,μ,ν,i) :: t => (x,μ,i) :: (x,ν,i) :: pairs t

theorem ordered_prod (U : Links L) (t : List (Auxiliary L)) :
    orderedCoframe L U t = (t.map fun a ↦ coframe L U a.1 a.2.1 a.2.2).prod := by
  suffices h : ∀ B : Grassmann L,
      t.foldl (fun R a ↦ R * coframe L U a.1 a.2.1 a.2.2) B =
        B * (t.map fun a ↦ coframe L U a.1 a.2.1 a.2.2).prod by
    simpa only [orderedCoframe, one_mul] using h 1
  induction t with
  | nil => simp
  | cons a t ih => intro B; rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, mul_assoc]

theorem expansion_pairs (t : List (Insertion L)) :
    Expansion t (fun U ↦ orderedCoframe L U (pairs t)) := by
  simp only [ordered_prod]
  induction t with
  | nil => exact expansion_one
  | cons a t ih =>
    obtain ⟨x,μ,ν,i⟩ := a
    simpa only [pairs, List.map_cons, List.prod_cons, List.cons_append,
      List.nil_append, mul_assoc] using (metric_block x μ ν i).mul ih

/-- The exact finite zero-source moment, with no curvature weight or normalisation. -/
theorem moment_zero (a : ℂ) (t : List (Insertion L))
    (hz : ∀ w v, Tagged L w t v → weight w = 0) :
    coframeMoment L (fun _ _ ↦ cosmological a) 0 (pairs t) = 0 := by
  have he := (expansion_pairs t).mul (expansion_source (L := L) a)
  rw [List.append_nil] at he
  simpa only [coframeMoment, orderedSourceValue, diracCoframeExp, globalMatrix_eq9,
    Pi.zero_apply, zero_smul, Finset.sum_const_zero, nilExp_zero, one_mul] using he.vanish hz

open FiniteGrassmannAxisExchange in
theorem metricTwo_zero {N : ℕ} [NeZero N] (hN : 2 ∣ N) (a : ℂ)
    (x y : Site (cubic N)) (μ ν ρ τ : Fin 4) :
    metricTwo (fun U p ↦ closedSource (cubic N) U p a 0) x y μ ν ρ τ = 0 := by
  simp only [metricTwo, closedSource, source_zero_g2]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  exact moment_zero (L := cubic N) a [(x,μ,ν,i),(y,ρ,τ,j)]
    (fun _ _ h ↦ two_zero (fun _ ↦ hN) x y h.blocks)

/-- A nonzero ordered four-metric moment needs support with all four sites joined.
This implication gives neither a nonzero value nor a bound on the sum. -/
theorem four_support (hL : ∀ μ, 2 ∣ L.extent μ) (a : ℂ) (A B C D : Insertion L)
    (hn : coframeMoment L (fun _ _ ↦ cosmological a) 0 (pairs [A,B,C,D]) ≠ 0) :
    ∃ w v, Tagged L w [A,B,C,D] v ∧ weight w ≠ 0 ∧
      Joined w A.1 B.1 ∧ Joined w A.1 C.1 ∧ Joined w A.1 D.1 := by
  by_contra h
  apply hn
  apply moment_zero
  intro w v hw
  by_contra he
  exact h ⟨w,v,hw,he,four_together hL _ _ _ _ hw.blocks he⟩

abbrev MetricLabel (L : Torus) := Site L × Fin 4 × Fin 4

def insertAt (A : MetricLabel L) (i : Fin 4) : Insertion L :=
  (A.1, A.2.1, A.2.2, i)

/-- Unnormalised four-metric moment with the internal indices contracted separately. -/
def metricFour (a : ℂ) (A B C D : MetricLabel L) : ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, coframeMoment L (fun _ _ ↦ cosmological a) 0
    (pairs [insertAt A i, insertAt B j, insertAt C k, insertAt D l])

theorem metricFour_support (hL : ∀ μ, 2 ∣ L.extent μ) (a : ℂ) (A B C D : MetricLabel L)
    (hn : metricFour a A B C D ≠ 0) :
    ∃ i j k l w v, Tagged L w [insertAt A i, insertAt B j, insertAt C k, insertAt D l] v ∧
      weight w ≠ 0 ∧ Joined w A.1 B.1 ∧ Joined w A.1 C.1 ∧ Joined w A.1 D.1 := by
  by_contra h
  apply hn
  unfold metricFour
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_contra he
  exact h ⟨i,j,k,l,four_support hL a (insertAt A i) (insertAt B j)
    (insertAt C k) (insertAt D l) he⟩

end
end SKEFTHawking.ADW.FiniteGrassmannComponent
