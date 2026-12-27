import SKEFTHawking.ADW.FiniteGrassmannDiracBerezin
import SKEFTHawking.ADW.TipGauge
import SKEFTHawking.Spin4VectorCarrier

/-!
# Link sign symmetries and gauge covariance of the finite Grassmann coframe model

The central element `(-1, -1)` of `Spin(4)` acts on a link by a sign on its Dirac matrix.
Left multiplication of any set of links by it preserves the link Haar measure, so an
integrand that is odd under such a flip integrates to zero.

* `flip_rule`: a word of coframe parts that uses the flipped links an odd number of times,
  multiplied by any cofactor the flip fixes, has zero Berezin–Haar integral.
* `even_use_rule`: with the flip of one link, a product of coframe parts integrates to zero
  unless every link is used an even number of times.
* `line_rule`: a product of coframes with an odd number of coframes of axis `μ₀` on one
  lattice line along `μ₀` integrates to zero.
* `plaquetteClosed_flip`: the sign of the closed curvature word under an arbitrary flip is the
  product of the signs of its four edges. The flip of every link of one axis in one layer
  fixes both curvature words (`plaquetteClosed_flip_layer`, `plaquettePrinted_flip_layer`),
  so `layer_rule` holds with any function of the closed words as cofactor. For
  `k ≠ l` and extent above one along `l`, the flip of the link `(x, k)` and the flip of the
  `k`-line through `x` negate the closed word at `x` in the plane `(k, l)`
  (`plaquetteClosed_flip_link`, `plaquetteClosed_flip_line`), so the even-use and line rules
  are statements about words of coframes without a curvature insertion.
* `word_integrable`, `coframe_word_integrable`, `flip_rule_integrable`: the integrands are
  continuous on the compact link space (for `flip_rule` and `layer_rule`, when the cofactor
  is), so the
  vanishing is not the convention for non-integrable functions.
* `coframe_gauge`: under site rotations of the fermions and `U(x, μ) ↦ g(x+μ) U(x, μ) g(x)⁻¹`
  the coframe at `x` is mapped to a real combination of the coframes at `x`, with
  coefficients that depend on `g x` and the internal index alone. That the coefficient matrix
  is a rotation is not stated.
* `plaquetteClosed_gauge`: the closed word transforms by conjugation with `g x` under the same
  link action. `plaquettePrinted_not_gauge_covariant` gives a site rotation and a link field
  for which the rotated printed word is not a conjugate of the original by any `Spin(4)`
  frame. The printed word is the closed
  loop of the opposite link convention, the one of `LatticeGauge.holonomy_gauge_covariant`.

No partition function, metric correlator or thermodynamic limit is evaluated here.
-/

open scoped BigOperators
open Matrix MeasureTheory
open scoped SKEFTHawking.ADW.FiniteGrassmannEvaluation

namespace SKEFTHawking.ADW.FiniteGrassmannLinkSymmetry
open FiniteGrassmannCoframe FiniteGrassmannSourceAuxiliary FiniteGrassmannDiracBerezin

open Classical in
/-- The central element `(-1, -1)` on the chosen links, the identity elsewhere. -/
noncomputable def flip (L : Torus) (s : Site L → Fin 4 → Prop) : Links L :=
  fun x μ ↦ if s x μ then (minusIdentitySU2, minusIdentitySU2) else 1

theorem dirac_centre_mul (U : Spin4) :
    dirac ((minusIdentitySU2, minusIdentitySU2) * U) = -dirac U := by
  ext i j
  obtain ⟨i, rfl⟩ := diracIndex.surjective i
  obtain ⟨j, rfl⟩ := diracIndex.surjective j
  cases i <;> cases j <;>
    simp [dirac, Matrix.reindex_apply, Matrix.submatrix, minusIdentitySU2, Matrix.neg_apply]

open Classical in
theorem dirac_flip_mul (L : Torus) (s : Site L → Fin 4 → Prop) (U : Links L)
    (x : Site L) (μ : Fin 4) :
    dirac ((flip L s * U) x μ) = if s x μ then -dirac (U x μ) else dirac (U x μ) := by
  change dirac (flip L s x μ * U x μ) = _
  unfold flip
  split_ifs
  · exact dirac_centre_mul _
  · rw [one_mul]

/-- An integrand that is odd under left multiplication by a fixed link field has zero
Haar integral. No integrability hypothesis is needed. -/
theorem integral_eq_zero_of_odd (L : Torus) (g : Links L) (F : Links L → ℂ)
    (h : ∀ U, F (g * U) = -F U) : ∫ U, F U ∂linkHaar L = 0 := by
  have h1 : ∫ U, F (g * U) ∂linkHaar L = ∫ U, F U ∂linkHaar L :=
    integral_mul_left_eq_self F g
  simp only [h, integral_neg] at h1
  linear_combination (-1 / 2 : ℂ) * h1

theorem bilinear_neg (L : Torus) (y z : Site L) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    bilinear L y z (-A) = -bilinear L y z A := by
  simp [bilinear, Finset.sum_neg_distrib]

/-- The two coframe terms that use the link `(x, μ)`. -/
noncomputable def forwardPart (L : Torus) (U : Links L) (x : Site L) (μ C : Fin 4) :
    Grassmann L :=
  (1/4 : ℂ) • (bilinear L x (forward L x μ) (gamma C * (dirac (U x μ))ᴴ)
    - bilinear L (forward L x μ) x (dirac (U x μ) * gamma C))

/-- The two coframe terms that use the link `(x - μ, μ)`. -/
noncomputable def backwardPart (L : Torus) (U : Links L) (x : Site L) (μ C : Fin 4) :
    Grassmann L :=
  (1/4 : ℂ) • (bilinear L (backward L x μ) x ((dirac (U (backward L x μ) μ))ᴴ * gamma C)
    - bilinear L x (backward L x μ) (gamma C * dirac (U (backward L x μ) μ)))

theorem coframe_eq_parts (L : Torus) (U : Links L) (x : Site L) (μ C : Fin 4) :
    coframe L U x μ C = forwardPart L U x μ C + backwardPart L U x μ C := by
  unfold coframe forwardPart backwardPart
  rw [← smul_add]
  congr 1
  abel

open Classical in
theorem forwardPart_flip (L : Torus) (s : Site L → Fin 4 → Prop) (U : Links L)
    (x : Site L) (μ C : Fin 4) :
    forwardPart L (flip L s * U) x μ C =
      if s x μ then -forwardPart L U x μ C else forwardPart L U x μ C := by
  unfold forwardPart
  rw [dirac_flip_mul]
  split_ifs
  · simp only [conjTranspose_neg, mul_neg, neg_mul, bilinear_neg]
    rw [← smul_neg]
    congr 1
    abel
  · rfl

open Classical in
theorem backwardPart_flip (L : Torus) (s : Site L → Fin 4 → Prop) (U : Links L)
    (x : Site L) (μ C : Fin 4) :
    backwardPart L (flip L s * U) x μ C =
      if s (backward L x μ) μ then -backwardPart L U x μ C else backwardPart L U x μ C := by
  unfold backwardPart
  rw [dirac_flip_mul]
  split_ifs
  · simp only [conjTranspose_neg, mul_neg, neg_mul, bilinear_neg]
    rw [← smul_neg]
    congr 1
    abel
  · rfl

/-- One use of a link by a coframe term: the site, axis and internal index of the coframe,
and whether the forward or the backward part is taken. -/
structure Use (L : Torus) where
  site : Site L
  axis : Fin 4
  index : Fin 4
  fwd : Bool

/-- The link a use sits on. -/
def Use.link {L : Torus} (u : Use L) : Site L × Fin 4 :=
  if u.fwd then (u.site, u.axis) else (backward L u.site u.axis, u.axis)

/-- The Grassmann element of a use. -/
noncomputable def Use.value {L : Torus} (U : Links L) (u : Use L) : Grassmann L :=
  if u.fwd then forwardPart L U u.site u.axis u.index
  else backwardPart L U u.site u.axis u.index

open Classical in
theorem Use.value_flip {L : Torus} (s : Site L → Fin 4 → Prop) (U : Links L) (u : Use L) :
    u.value (flip L s * U) = if s u.link.1 u.link.2 then -u.value U else u.value U := by
  unfold Use.value Use.link
  cases u.fwd
  · simpa using backwardPart_flip L s U u.site u.axis u.index
  · simpa using forwardPart_flip L s U u.site u.axis u.index

open Classical in
theorem word_flip {L : Torus} (s : Site L → Fin 4 → Prop) (U : Links L) (w : List (Use L)) :
    (w.map (Use.value (flip L s * U))).prod =
      (-1 : ℂ) ^ (w.countP fun u ↦ decide (s u.link.1 u.link.2)) •
        (w.map (Use.value U)).prod := by
  induction w with
  | nil => simp
  | cons u w ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih, Use.value_flip,
      List.countP_cons]
    by_cases h : s u.link.1 u.link.2
    · simp [h, pow_succ]
    · simp [h]

open Classical in
/-- **Flip rule.** A word that uses the flipped links an odd number of times, multiplied by
any cofactor that the flip fixes, has zero Berezin–Haar integral. -/
theorem flip_rule (L : Torus) (s : Site L → Fin 4 → Prop) (w : List (Use L))
    (G : Links L → Grassmann L) (hG : ∀ U, G (flip L s * U) = G U)
    (h : Odd (w.countP fun u ↦ decide (s u.link.1 u.link.2))) :
    ∫ U, berezin L ((w.map (Use.value U)).prod * G U) ∂linkHaar L = 0 := by
  apply integral_eq_zero_of_odd L (flip L s)
  intro U
  rw [word_flip, hG, h.neg_one_pow, neg_one_smul, neg_mul, map_neg]

open Classical in
/-- **Even-use rule.** A product of coframe parts in which some link is used an odd number
of times has zero Berezin–Haar integral. -/
theorem even_use_rule (L : Torus) (w : List (Use L)) (ℓ : Site L × Fin 4)
    (h : Odd (w.countP fun u ↦ decide (u.link = ℓ))) :
    ∫ U, berezin L ((w.map (Use.value U)).prod) ∂linkHaar L = 0 := by
  have := flip_rule L (fun x μ ↦ (x, μ) = ℓ) w (fun _ ↦ 1) (fun _ ↦ rfl) (by convert h)
  simpa only [mul_one] using this

/-! ### Integrability -/

/-- Multiplication in the finite Grassmann algebra is jointly continuous. -/
theorem grassmann_mul_continuous (L : Torus) {X : Type*} [TopologicalSpace X]
    {f g : X → Grassmann L} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun u ↦ f u * g u :=
  (LinearMap.mul ℂ (Grassmann L)).toContinuousBilinearMap.continuous₂.comp (hf.prodMk hg)

/-- A bilinear is continuous in its matrix. -/
theorem bilinear_continuous (L : Torus) (y z : Site L) {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin 4) (Fin 4) ℂ} (hA : Continuous A) :
    Continuous fun u ↦ bilinear L y z (A u) := by
  unfold bilinear
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  exact (hA.matrix_elem i j).smul
    (continuous_const : Continuous fun _ : X ↦ pair L (y, Sum.inr i) (z, Sum.inl j))

/-- Each coframe part is continuous in the links. -/
theorem Use.value_continuous {L : Torus} (u : Use L) : Continuous fun U : Links L ↦ u.value U := by
  have hγ : Continuous (fun _ : Links L ↦ gamma u.index) := continuous_const
  unfold Use.value forwardPart backwardPart
  split_ifs
  · exact ((bilinear_continuous L _ _
      (hγ.matrix_mul (link_dirac_continuous L _ _).matrix_conjTranspose)).sub
      (bilinear_continuous L _ _ ((link_dirac_continuous L _ _).matrix_mul hγ))).const_smul
        (1/4 : ℂ)
  · exact ((bilinear_continuous L _ _
      ((link_dirac_continuous L _ _).matrix_conjTranspose.matrix_mul hγ)).sub
      (bilinear_continuous L _ _ (hγ.matrix_mul (link_dirac_continuous L _ _)))).const_smul
        (1/4 : ℂ)

/-- A word of coframe parts is continuous in the links. -/
theorem word_continuous {L : Torus} (w : List (Use L)) :
    Continuous fun U : Links L ↦ (w.map (Use.value U)).prod := by
  induction w with
  | nil => simpa using continuous_const
  | cons u w ih => simpa using grassmann_mul_continuous L (Use.value_continuous u) ih

/-- The integrand of the even-use rule is integrable. -/
theorem word_integrable {L : Torus} (w : List (Use L)) :
    Integrable (fun U : Links L ↦ berezin L ((w.map (Use.value U)).prod)) (linkHaar L) :=
  ((berezin_continuous L).comp (word_continuous w)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The integrand of the flip rule is integrable for a continuous cofactor. -/
theorem flip_rule_integrable {L : Torus} (w : List (Use L)) (G : Links L → Grassmann L)
    (hG : Continuous G) :
    Integrable (fun U ↦ berezin L ((w.map (Use.value U)).prod * G U)) (linkHaar L) :=
  ((berezin_continuous L).comp
    (grassmann_mul_continuous L (word_continuous w) hG)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

open Classical in
/-- A coframe is an eigenvector of a flip that treats its two links alike. -/
theorem coframe_flip (L : Torus) (s : Site L → Fin 4 → Prop) (U : Links L)
    (x : Site L) (μ C : Fin 4) (hs : s (backward L x μ) μ ↔ s x μ) :
    coframe L (flip L s * U) x μ C = if s x μ then -coframe L U x μ C else coframe L U x μ C := by
  rw [coframe_eq_parts, coframe_eq_parts, forwardPart_flip, backwardPart_flip]
  by_cases h : s x μ
  · simp [h, hs.mpr h, add_comm]
  · simp [h, mt hs.mp h]

/-- The links of axis `μ₀` on the lattice line through `x₀`. -/
def lineSet (L : Torus) (x₀ : Site L) (μ₀ : Fin 4) : Site L → Fin 4 → Prop :=
  fun x μ ↦ μ = μ₀ ∧ ∀ ν, ν ≠ μ₀ → x ν = x₀ ν

theorem backward_apply_of_ne (L : Torus) (x : Site L) (μ ν : Fin 4) (h : ν ≠ μ) :
    (backward L x μ) ν = x ν := by
  simp [backward, h]

theorem forward_apply_of_ne (L : Torus) (x : Site L) (μ ν : Fin 4) (h : ν ≠ μ) :
    (forward L x μ) ν = x ν := by
  simp [forward, h]

theorem lineSet_backward (L : Torus) (x₀ : Site L) (μ₀ : Fin 4) (x : Site L) (μ : Fin 4) :
    lineSet L x₀ μ₀ (backward L x μ) μ ↔ lineSet L x₀ μ₀ x μ := by
  unfold lineSet
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, fun ν hν ↦ by rw [← h ν hν, backward_apply_of_ne L x _ ν hν]⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, fun ν hν ↦ by rw [backward_apply_of_ne L x _ ν hν, h ν hν]⟩

open Classical in
theorem coframe_word_flip {L : Torus} (s : Site L → Fin 4 → Prop) (U : Links L)
    (hs : ∀ x μ, s (backward L x μ) μ ↔ s x μ) (w : List (Site L × Fin 4 × Fin 4)) :
    (w.map fun a ↦ coframe L (flip L s * U) a.1 a.2.1 a.2.2).prod =
      (-1 : ℂ) ^ (w.countP fun a ↦ decide (s a.1 a.2.1)) •
        (w.map fun a ↦ coframe L U a.1 a.2.1 a.2.2).prod := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih,
      coframe_flip L s U a.1 a.2.1 a.2.2 (hs _ _), List.countP_cons]
    by_cases h : s a.1 a.2.1
    · simp [h, pow_succ]
    · simp [h]

open Classical in
/-- **Line rule.** A product of coframes with an odd number of coframes of axis `μ₀` on the
lattice line through `x₀` has zero Berezin–Haar integral. -/
theorem line_rule (L : Torus) (w : List (Site L × Fin 4 × Fin 4)) (x₀ : Site L) (μ₀ : Fin 4)
    (h : Odd (w.countP fun a ↦ decide (lineSet L x₀ μ₀ a.1 a.2.1))) :
    ∫ U, berezin L ((w.map fun a ↦ coframe L U a.1 a.2.1 a.2.2).prod) ∂linkHaar L = 0 := by
  apply integral_eq_zero_of_odd L (flip L (lineSet L x₀ μ₀))
  intro U
  rw [coframe_word_flip _ _ (lineSet_backward L x₀ μ₀), h.neg_one_pow, neg_one_smul, map_neg]

/-- A coframe is continuous in the links. -/
theorem coframe_continuous (L : Torus) (x : Site L) (μ C : Fin 4) :
    Continuous fun U : Links L ↦ coframe L U x μ C := by
  have h := (Use.value_continuous (⟨x, μ, C, true⟩ : Use L)).add
    (Use.value_continuous (⟨x, μ, C, false⟩ : Use L))
  refine h.congr fun U ↦ ?_
  simp [Use.value, coframe_eq_parts]

/-- The integrand of the line rule is integrable. -/
theorem coframe_word_integrable (L : Torus) (w : List (Site L × Fin 4 × Fin 4)) :
    Integrable (fun U : Links L ↦
      berezin L ((w.map fun a ↦ coframe L U a.1 a.2.1 a.2.2).prod)) (linkHaar L) := by
  have h : Continuous fun U : Links L ↦
      (w.map fun a ↦ coframe L U a.1 a.2.1 a.2.2).prod := by
    induction w with
    | nil => simpa using continuous_const
    | cons a w ih => simpa using grassmann_mul_continuous L (coframe_continuous L _ _ _) ih
  exact ((berezin_continuous L).comp h).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-! ## The curvature words under link flips -/

open Classical in
/-- **Sign of the closed word under a flip**: one sign for each of its four edges. -/
theorem plaquetteClosed_flip (L : Torus) (s : Site L → Fin 4 → Prop) (U : Links L)
    (x : Site L) (k l : Fin 4) :
    plaquetteClosed L (flip L s * U) x k l =
      ((if s x l then -1 else 1) * (if s (forward L x l) k then -1 else 1) *
        (if s (forward L x k) l then -1 else 1) * (if s x k then -1 else 1) : ℂ) •
          plaquetteClosed L U x k l := by
  unfold plaquetteClosed
  simp only [dirac_flip_mul]
  split_ifs <;> simp

open Classical in
/-- The same sign rule for the printed word. -/
theorem plaquettePrinted_flip (L : Torus) (s : Site L → Fin 4 → Prop) (U : Links L)
    (x : Site L) (k l : Fin 4) :
    plaquettePrinted L (flip L s * U) x k l =
      ((if s x l then -1 else 1) * (if s (forward L x l) k then -1 else 1) *
        (if s (forward L x k) l then -1 else 1) * (if s x k then -1 else 1) : ℂ) •
          plaquettePrinted L U x k l := by
  unfold plaquettePrinted
  simp only [dirac_flip_mul]
  split_ifs <;> simp

theorem dirac_conj_mul (a : Spin4) : (dirac a)ᴴ * dirac a = 1 :=
  mul_eq_one_comm.mp (dirac_unitary a)

/-- A plaquette with equal axes is trivial. -/
theorem plaquetteClosed_self (L : Torus) (U : Links L) (x : Site L) (k : Fin 4) :
    plaquetteClosed L U x k k = 1 := by
  unfold plaquetteClosed
  rw [mul_assoc (dirac (U x k))ᴴ, dirac_conj_mul, mul_one, dirac_conj_mul]

theorem plaquettePrinted_self (L : Torus) (U : Links L) (x : Site L) (k : Fin 4) :
    plaquettePrinted L U x k k = 1 := by
  unfold plaquettePrinted
  rw [mul_assoc (dirac (U x k)), dirac_unitary, mul_one, dirac_unitary]

/-- The links of axis `μ₀` that start in the layer `x μ₀ = c`. -/
def layerSet (L : Torus) (μ₀ : Fin 4) (c : ZMod (L.extent μ₀)) : Site L → Fin 4 → Prop :=
  fun x μ ↦ μ = μ₀ ∧ x μ₀ = c

theorem layerSet_forward (L : Torus) (μ₀ : Fin 4) (c : ZMod (L.extent μ₀)) (x : Site L)
    (k l : Fin 4) (hkl : k ≠ l) :
    layerSet L μ₀ c (forward L x l) k ↔ layerSet L μ₀ c x k := by
  unfold layerSet
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, by rwa [forward_apply_of_ne L x l _ hkl] at h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, by rwa [forward_apply_of_ne L x l _ hkl]⟩

/-- **The layer flip fixes the closed word.** -/
theorem plaquetteClosed_flip_layer (L : Torus) (μ₀ : Fin 4) (c : ZMod (L.extent μ₀))
    (U : Links L) (x : Site L) (k l : Fin 4) :
    plaquetteClosed L (flip L (layerSet L μ₀ c) * U) x k l = plaquetteClosed L U x k l := by
  by_cases h : k = l
  · subst h
    rw [plaquetteClosed_self, plaquetteClosed_self]
  · rw [plaquetteClosed_flip]
    have hk := layerSet_forward L μ₀ c x k l h
    have hl := layerSet_forward L μ₀ c x l k (Ne.symm h)
    by_cases h1 : layerSet L μ₀ c x k <;> by_cases h2 : layerSet L μ₀ c x l <;>
      simp [h1, h2, hk, hl]

/-- The layer flip fixes the printed word. -/
theorem plaquettePrinted_flip_layer (L : Torus) (μ₀ : Fin 4) (c : ZMod (L.extent μ₀))
    (U : Links L) (x : Site L) (k l : Fin 4) :
    plaquettePrinted L (flip L (layerSet L μ₀ c) * U) x k l = plaquettePrinted L U x k l := by
  by_cases h : k = l
  · subst h
    rw [plaquettePrinted_self, plaquettePrinted_self]
  · rw [plaquettePrinted_flip]
    have hk := layerSet_forward L μ₀ c x k l h
    have hl := layerSet_forward L μ₀ c x l k (Ne.symm h)
    by_cases h1 : layerSet L μ₀ c x k <;> by_cases h2 : layerSet L μ₀ c x l <;>
      simp [h1, h2, hk, hl]

open Classical in
/-- **Layer rule.** A word of coframe parts that uses the links of one layer an odd number of
times, multiplied by any function of the closed curvature words, has zero Berezin–Haar
integral. -/
theorem layer_rule (L : Torus) (μ₀ : Fin 4) (c : ZMod (L.extent μ₀)) (w : List (Use L))
    (Φ : (Site L → Curvature) → Grassmann L)
    (h : Odd (w.countP fun u ↦ decide (layerSet L μ₀ c u.link.1 u.link.2))) :
    ∫ U, berezin L ((w.map (Use.value U)).prod * Φ (plaquetteClosed L U)) ∂linkHaar L = 0 := by
  have hG : ∀ U, (fun U ↦ Φ (plaquetteClosed L U)) (flip L (layerSet L μ₀ c) * U) =
      (fun U ↦ Φ (plaquetteClosed L U)) U := fun U ↦
    congrArg Φ (funext fun x ↦ funext fun k ↦ funext fun l ↦ plaquetteClosed_flip_layer L μ₀ c U x k l)
  exact flip_rule L (layerSet L μ₀ c) w (fun U ↦ Φ (plaquetteClosed L U)) hG h

/-- A forward step along an axis of extent above one changes that coordinate. -/
theorem forward_ne_self (L : Torus) (x : Site L) (l : Fin 4) (h : 1 < L.extent l) :
    forward L x l l ≠ x l := by
  have : Fact (1 < L.extent l) := ⟨h⟩
  simp [forward]

/-- **The line flip negates the closed word based on the line.** -/
theorem plaquetteClosed_flip_line (L : Torus) (U : Links L) (x : Site L) (k l : Fin 4)
    (hkl : k ≠ l) (h : 1 < L.extent l) :
    plaquetteClosed L (flip L (lineSet L x k) * U) x k l = -plaquetteClosed L U x k l := by
  have h1 : lineSet L x k x k := ⟨rfl, fun _ _ ↦ rfl⟩
  have h2 : ¬ lineSet L x k (forward L x l) k :=
    fun h' ↦ forward_ne_self L x l h (h'.2 l hkl.symm)
  have h3 : ∀ y, ¬ lineSet L x k y l := fun _ h' ↦ hkl h'.1.symm
  rw [plaquetteClosed_flip]
  simp [h1, h2, h3]

/-- **The flip of the base link negates the closed word.** -/
theorem plaquetteClosed_flip_link (L : Torus) (U : Links L) (x : Site L) (k l : Fin 4)
    (hkl : k ≠ l) (h : 1 < L.extent l) :
    plaquetteClosed L (flip L (fun y μ ↦ y = x ∧ μ = k) * U) x k l =
      -plaquetteClosed L U x k l := by
  have h2 : forward L x l ≠ x := fun h' ↦ forward_ne_self L x l h (congrFun h' l)
  rw [plaquetteClosed_flip]
  simp [h2, hkl.symm]

/-! ## Gauge covariance -/

theorem dirac_mul (a b : Spin4) : dirac (a * b) = dirac a * dirac b := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ diracIndex
  change E (fromBlocks (a.1.val * b.1.val) 0 0 (a.2.val * b.2.val)) =
    E (fromBlocks a.1.val 0 0 a.2.val) * E (fromBlocks b.1.val 0 0 b.2.val)
  rw [← map_mul, fromBlocks_multiply]
  simp only [zero_mul, mul_zero, add_zero, zero_add]

theorem dirac_inv (a : Spin4) : dirac a⁻¹ = (dirac a)ᴴ := by
  have h : dirac a⁻¹ * dirac a = 1 := by rw [← dirac_mul, inv_mul_cancel, dirac_identity]
  calc dirac a⁻¹ = dirac a⁻¹ * (dirac a * (dirac a)ᴴ) := by rw [dirac_unitary, mul_one]
    _ = (dirac a)ᴴ := by rw [← mul_assoc, h, one_mul]

/-- Site rotations act on links with the convention fixed by `coframe`, whose forward
hopping block is `ψ̄_x γ U(x, μ)ᴴ ψ_(x+μ)`. -/
def gauge (L : Torus) (g : Site L → Spin4) (U : Links L) : Links L :=
  fun x μ ↦ g (forward L x μ) * U x μ * (g x)⁻¹

theorem dirac_gauge (L : Torus) (g : Site L → Spin4) (U : Links L) (x : Site L) (μ : Fin 4) :
    dirac (gauge L g U x μ) = dirac (g (forward L x μ)) * dirac (U x μ) * (dirac (g x))ᴴ := by
  unfold gauge
  rw [dirac_mul, dirac_mul, dirac_inv]

theorem forward_comm (L : Torus) (x : Site L) (k l : Fin 4) :
    forward L (forward L x k) l = forward L (forward L x l) k := by
  simp [forward, add_right_comm]

section
variable (L : Torus) (g : Site L → Spin4) (U : Links L) (x : Site L) (μ C : Fin 4)

/-- The gamma matrix rotated by the site frame at the anchor of a coframe. -/
noncomputable def rotGamma (a : Spin4) (C : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  (dirac a)ᴴ * gamma C * dirac a

/-- Forward block: gauging the link conjugates the matrix by the frames at its two sites and
replaces `gamma C` by `rotGamma (g x) C`. -/
theorem hopping_gauge_1 : gamma C * (dirac (gauge L g U x μ))ᴴ =
    dirac (g x) * (rotGamma (g x) C * (dirac (U x μ))ᴴ) * (dirac (g (forward L x μ)))ᴴ := by
  rw [dirac_gauge, rotGamma]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, ← mul_assoc, dirac_unitary, one_mul]

/-- Reverse forward block. -/
theorem hopping_gauge_2 : dirac (gauge L g U x μ) * gamma C =
    dirac (g (forward L x μ)) * (dirac (U x μ) * rotGamma (g x) C) * (dirac (g x))ᴴ := by
  rw [dirac_gauge, rotGamma]
  have h : ∀ X : Matrix (Fin 4) (Fin 4) ℂ, X * dirac (g x) * (dirac (g x))ᴴ = X := fun X ↦ by
    rw [mul_assoc, dirac_unitary, mul_one]
  simp only [← mul_assoc, h]

/-- Backward block. -/
theorem hopping_gauge_3 : gamma C * dirac (gauge L g U (backward L x μ) μ) =
    dirac (g x) * (rotGamma (g x) C * dirac (U (backward L x μ) μ)) *
      (dirac (g (backward L x μ)))ᴴ := by
  rw [dirac_gauge, rotGamma, forward_backward]
  simp only [← mul_assoc, dirac_unitary, one_mul]

/-- Reverse backward block. -/
theorem hopping_gauge_4 : (dirac (gauge L g U (backward L x μ) μ))ᴴ * gamma C =
    dirac (g (backward L x μ)) * ((dirac (U (backward L x μ) μ))ᴴ * rotGamma (g x) C) *
      (dirac (g x))ᴴ := by
  rw [dirac_gauge, rotGamma, forward_backward]
  have h : ∀ X : Matrix (Fin 4) (Fin 4) ℂ, X * dirac (g x) * (dirac (g x))ᴴ = X := fun X ↦ by
    rw [mul_assoc, dirac_unitary, mul_one]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, ← mul_assoc, h]
end

/-- The rotated gamma matrix is a real combination of the four gamma matrices. -/
theorem rotGamma_expand (a : Spin4) (C : Fin 4) :
    ∃ r : Fin 4 → ℝ, rotGamma a C = ∑ D, (r D : ℂ) • gamma D := by
  have hinv : rotGamma a C = Spin4VectorCarrier.offDiagonal
      (Spin4VectorCarrier.vectorAction a⁻¹ (q C)) := by
    rw [← Spin4VectorCarrier.dirac_conjugation_offDiagonal, Spin4VectorCarrier.offDiagonal_q,
      dirac_inv, conjTranspose_conjTranspose, rotGamma]
  obtain ⟨y, hy⟩ := Spin4VectorCarrier.quaternionBlocks_stable a⁻¹
    ⟨q C, Spin4VectorCarrier.q_mem C⟩
  change QuaternionSU2Sphere.realBlock y = _ at hy
  refine ⟨![-y 1, -y 2, -y 3, y 0], ?_⟩
  have hs : QuaternionSU2Sphere.realBlock y =
      ∑ D, (![-y 1, -y 2, -y 3, y 0] D : ℝ) • q D := by
    have h : y = ∑ D, (![-y 1, -y 2, -y 3, y 0] D) • Spin4VectorCarrier.sourceAxis D := by
      funext i
      fin_cases i <;> simp [Fin.sum_univ_four, Spin4VectorCarrier.sourceAxis]
    calc QuaternionSU2Sphere.realBlock y = Spin4VectorCarrier.quaternionBlockLinear y := rfl
      _ = _ := by
        conv_lhs => rw [h]
        rw [map_sum]
        refine Finset.sum_congr rfl fun D _ ↦ ?_
        rw [map_smul, Spin4VectorCarrier.q_eq_realBlock]; rfl
  rw [hinv, ← hy, hs, map_sum]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [map_smul, Spin4VectorCarrier.offDiagonal_q]
  ext i j; simp [Complex.real_smul]

theorem bilinear_smul_sum (L : Torus) (y z : Site L) (r : Fin 4 → ℂ)
    (A : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    bilinear L y z (∑ D, r D • A D) = ∑ D, r D • bilinear L y z (A D) := by
  simp only [bilinear, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_smul,
    Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ ↦ Finset.univ) (by simp)]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]

/-- **The coframe is gauge covariant.** Rotating the fermions and the links by the same site
frames maps the coframe at `x` to a real combination of the coframes at `x`, with
coefficients that depend only on `g x` and the internal index. -/
theorem coframe_gauge (a : Spin4) (C : Fin 4) :
    ∃ r : Fin 4 → ℝ, ∀ (L : Torus) (g : Site L → Spin4) (x : Site L), g x = a →
      ∀ (U : Links L) (μ : Fin 4),
        TipGauge.gauge L g (coframe L (gauge L g U) x μ C) =
          ∑ D, (r D : ℂ) • coframe L U x μ D := by
  obtain ⟨r, hr⟩ := rotGamma_expand a C
  refine ⟨r, fun L g x hg U μ ↦ ?_⟩
  subst hg
  have hc : ∀ (a : Spin4) (X : Matrix (Fin 4) (Fin 4) ℂ), (dirac a)ᴴ * (dirac a * X) = X :=
    fun a X ↦ by rw [← mul_assoc, dirac_conj_mul, one_mul]
  unfold coframe
  rw [hopping_gauge_1, hopping_gauge_2, hopping_gauge_3, hopping_gauge_4]
  simp only [map_smul, map_add, map_sub, TipGauge.gauge_bilinear, mul_assoc, dirac_conj_mul,
    hc, mul_one]
  simp only [hr, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, bilinear_smul_sum]
  simp only [smul_comm _ (1/4 : ℂ), ← Finset.smul_sum, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

private theorem telescope (A B C D P Q R S : Matrix (Fin 4) (Fin 4) ℂ)
    (hB : Bᴴ * B = 1) (hC : Cᴴ * C = 1) (hD : Dᴴ * D = 1) :
    (B * P * Aᴴ)ᴴ * (C * Q * Bᴴ)ᴴ * (C * R * Dᴴ) * (D * S * Aᴴ) =
      A * (Pᴴ * Qᴴ * R * S) * Aᴴ := by
  have hB' : ∀ X : Matrix (Fin 4) (Fin 4) ℂ, Bᴴ * (B * X) = X := fun X ↦ by
    rw [← mul_assoc, hB, one_mul]
  have hC' : ∀ X : Matrix (Fin 4) (Fin 4) ℂ, Cᴴ * (C * X) = X := fun X ↦ by
    rw [← mul_assoc, hC, one_mul]
  have hD' : ∀ X : Matrix (Fin 4) (Fin 4) ℂ, Dᴴ * (D * X) = X := fun X ↦ by
    rw [← mul_assoc, hD, one_mul]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc, hB', hC', hD']

/-- **The closed word is gauge covariant.** -/
theorem plaquetteClosed_gauge (L : Torus) (g : Site L → Spin4) (U : Links L)
    (x : Site L) (k l : Fin 4) :
    plaquetteClosed L (gauge L g U) x k l =
      dirac (g x) * plaquetteClosed L U x k l * (dirac (g x))ᴴ := by
  unfold plaquetteClosed
  rw [dirac_gauge, dirac_gauge, dirac_gauge, dirac_gauge, forward_comm L x k l]
  exact telescope _ _ _ _ _ _ _ _ (dirac_conj_mul _) (dirac_conj_mul _) (dirac_conj_mul _)

/-- An `SU(2)` element that does not commute with `phaseSU2`. -/
private def turnSU2 : SU2 := ⟨!![0, 1; -1, 0], by
  constructor
  · change _ ∈ Matrix.unitaryGroup (Fin 2) ℂ
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · norm_num [Matrix.det_fin_two]⟩

private def turnSpin4 : Spin4 := (turnSU2, 1)

private theorem dirac_phase :
    dirac phaseSpin4 = !![Complex.I, 0, 0, 0; 0, -Complex.I, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem dirac_turn :
    dirac turnSpin4 = !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

open Classical in
/-- A site rotation that is nontrivial at the base corner and at its `0`-neighbour. -/
noncomputable def witnessGauge : Site controlTorus → Spin4 :=
  fun x ↦ if x = 0 then phaseSpin4 else
    if x = forward controlTorus 0 0 then turnSpin4 else 1

/-- On trivial links the printed word is the identity; after the site rotation
`witnessGauge` it is `diag(-1, -1, 1, 1)`. -/
theorem printed_witness_value :
    plaquettePrinted controlTorus (gauge controlTorus witnessGauge 1) 0 0 1 =
      !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  have h₀ : forward controlTorus 0 0 ≠ 0 := by decide
  have h₁ : forward controlTorus 0 1 ≠ 0 := by decide
  have h₂ : forward controlTorus 0 1 ≠ forward controlTorus 0 0 := by decide
  have h₃ : forward controlTorus (forward controlTorus 0 0) 1 ≠ 0 := by decide
  have h₄ : forward controlTorus (forward controlTorus 0 0) 1 ≠ forward controlTorus 0 0 := by
    decide
  have h₅ : forward controlTorus (forward controlTorus 0 1) 0 ≠ 0 := by decide
  have h₆ : forward controlTorus (forward controlTorus 0 1) 0 ≠ forward controlTorus 0 0 := by
    decide
  unfold plaquettePrinted
  simp only [dirac_gauge, Pi.one_apply, dirac_identity, mul_one, conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [witnessGauge, h₀, h₁, h₂, h₃, h₄, h₅, h₆, ite_true, ite_false, dirac_identity,
    conjTranspose_one, mul_one, one_mul]
  rw [dirac_phase, dirac_turn]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply, Matrix.vecMul,
      dotProduct]

/-- **The printed word is not gauge covariant.** There are a site rotation and a link field
for which the rotated printed word is not a conjugate of the original by any frame. -/
theorem plaquettePrinted_not_gauge_covariant :
    ∃ (g : Site controlTorus → Spin4) (U : Links controlTorus), ∀ a : Spin4,
      plaquettePrinted controlTorus (gauge controlTorus g U) 0 0 1 ≠
        dirac a * plaquettePrinted controlTorus U 0 0 1 * (dirac a)ᴴ := by
  refine ⟨witnessGauge, 1, fun a h ↦ ?_⟩
  have h1 : plaquettePrinted controlTorus 1 0 0 1 = 1 :=
    identity_plaquettePrinted controlTorus 0 0 1
  rw [printed_witness_value, h1, mul_one, dirac_unitary] at h
  have := congrFun (congrFun h 0) 0
  norm_num at this

end SKEFTHawking.ADW.FiniteGrassmannLinkSymmetry
