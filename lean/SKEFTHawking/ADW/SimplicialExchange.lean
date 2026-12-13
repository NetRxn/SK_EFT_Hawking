import SKEFTHawking.ADW.SimplicialSource
import SKEFTHawking.ADW.SimplicialCharge
import SKEFTHawking.ADW.SimplicialScalarSupport

/-!
# Charge exchange on the exterior algebra and the ordered scalar-source slice

The transformation uses the two off-diagonal blocks J and -J on independent
unbarred and barred generators respectively. Reversing the generator order
contributes a separate minus sign. The top word is fixed in the existing
Berezin orientation. This gives support at fixed links. The stronger
seven-site constraint needs a measure-preserving relabeling and the two
orientation signs on the actual words.

The finite vertex labels do not impose periodic adjacency. The monic
coefficient is computed here. The lower coefficients in SimplicialScalarRoot
remain separate inputs from the patch calculation.
-/

namespace SKEFTHawking.ADW.SimplicialSelection
open FiniteGrassmannCoframe FiniteGrassmannDiracBerezin FiniteGrassmannEvaluation
open Matrix
noncomputable section

variable (L : Torus)

/-- The signed exchange on the degree-one generators. -/
def chargeLinear : Coordinate L →ₗ[ℂ] Coordinate L :=
  (Pi.basisFun ℂ (Gen L)).constr ℂ fun (x,a) ↦
    match a with
    | .inl i => signJ i • Pi.basisFun ℂ (Gen L) (x, Sum.inr (mate i))
    | .inr i => (-signJ i) • Pi.basisFun ℂ (Gen L) (x, Sum.inl (mate i))

def charge : Grassmann L →ₐ[ℂ] Grassmann L := ExteriorAlgebra.map (chargeLinear L)

theorem charge_psi (x : Site L) (i : Fin 4) :
    charge L (psi L x i) = signJ i • barpsi L x (mate i) := by
  simp only [charge, psi, barpsi, theta, ExteriorAlgebra.map_apply_ι, chargeLinear,
    Module.Basis.constr_basis, map_smul]

theorem charge_bar (x : Site L) (i : Fin 4) :
    charge L (barpsi L x i) = (-signJ i) • psi L x (mate i) := by
  simp only [charge, psi, barpsi, theta, ExteriorAlgebra.map_apply_ι, chargeLinear,
    Module.Basis.constr_basis, map_smul]

theorem charge_pair (x y : Site L) (i j : Fin 4) :
    charge L (pair L (x,.inr i) (y,.inl j)) =
      (signJ i * signJ j) • pair L (y,.inr (mate j)) (x,.inl (mate i)) := by
  change charge L (barpsi L x i * psi L y j) = _
  rw [map_mul, charge_bar, charge_psi, smul_mul_assoc, mul_smul_comm]
  unfold psi barpsi pair
  rw [theta_odd_swap, smul_neg, neg_smul, smul_neg, smul_smul, neg_neg]

theorem charge_diag (x : Site L) (i : Fin 4) :
    charge L (pair L (x,.inr i) (x,.inl i)) =
      pair L (x,.inr (mate i)) (x,.inl (mate i)) := by
  rw [charge_pair, signJ_mul_self, one_smul]

def diagPair (x : Site L) (i : Fin 4) : bilinearAlgebra L :=
  ⟨pair L (x,.inr i) (x,.inl i), pair_mem L _ _⟩

open scoped IsMulCommutative in
theorem charge_local (x : Site L) :
    charge L ((List.ofFn fun i : Fin 8 ↦ theta L (x,localSourceOrder i)).prod) =
      (List.ofFn fun i : Fin 8 ↦ theta L (x,localSourceOrder i)).prod := by
  have h : (List.ofFn fun i : Fin 8 ↦ theta L (x,localSourceOrder i)).prod =
      (bilinearAlgebra L).val (∏ i, diagPair L x i) := by
    rw [local_diagonal_source]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact Subtype.ext (rowFactor_basis L (x,i))
  rw [h]
  conv_rhs => rw [← mate.prod_comp (diagPair L x)]
  simp only [← List.prod_ofFn, map_list_prod, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  exact charge_diag L x i

theorem charge_top :
    charge L ((sourceBasis L).ExteriorAlgebra Finset.univ) =
      (sourceBasis L).ExteriorAlgebra Finset.univ := by
  rw [source_top_sites, map_list_prod, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  exact charge_local L _

/-- A linear change of generators fixing the oriented top word preserves the integral. -/
theorem berezin_of_top (f : Coordinate L →ₗ[ℂ] Coordinate L)
    (ht : ExteriorAlgebra.map f ((sourceBasis L).ExteriorAlgebra Finset.univ) =
      (sourceBasis L).ExteriorAlgebra Finset.univ)
    (X : Grassmann L) : berezin L (ExteriorAlgebra.map f X) = berezin L X := by
  have h : (berezin L).comp (ExteriorAlgebra.map f).toLinearMap = berezin L := by
    apply (sourceBasis L).ExteriorAlgebra.ext
    intro s
    change berezin L (ExteriorAlgebra.map f ((sourceBasis L).ExteriorAlgebra s)) = _
    by_cases he : s = Finset.univ
    · rw [he, ht]
    have hs : s.card ≠ volume L * 8 := by
      simpa using (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr he)).ne
    let t : Set.powersetCard (Fin (volume L * 8)) s.card := ⟨s,rfl⟩
    rw [show s = t.val from rfl, ExteriorAlgebra.basis_apply_powersetCard]
    unfold ExteriorAlgebra.ιMulti_family
    rw [ExteriorAlgebra.map_apply_ιMulti]
    exact (berezin_grade_zero L (ExteriorAlgebra.ιMulti_range ℂ _ (Set.mem_range_self _)) hs).trans
      (berezin_grade_zero L (ExteriorAlgebra.ιMulti_range ℂ _ (Set.mem_range_self _)) hs).symm
  exact LinearMap.congr_fun h X

/-- Charge exchange preserves the actual top coefficient on every element. -/
theorem charge_berezin (X : Grassmann L) : berezin L (charge L X) = berezin L X :=
  berezin_of_top L (chargeLinear L) (charge_top L) X

theorem charge_bilinear (x y : Site L) (M N : Matrix (Fin 4) (Fin 4) ℂ)
    (h : ∀ i j, N (mate j) (mate i) = signJ i * signJ j * M i j) :
    charge L (bilinear L x y M) = bilinear L y x N := by
  simp only [bilinear, map_sum, map_smul, charge_pair]
  conv_rhs => rw [Finset.sum_comm]
  apply Fintype.sum_equiv mate
  intro i
  apply Fintype.sum_equiv mate
  intro j
  rw [h, smul_smul, mul_comm (M i j)]

/-- Sum of the on-site scalar bilinears at all vertices. -/
def scalarSource : Grassmann L := ∑ x, bilinear L x x 1

theorem scalarSource_identity : scalarSource L = barMpsi L 1 := by
  unfold scalarSource barMpsi
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single x]
  · congr 1
    ext i j
    simp [Matrix.one_apply]
  · intro y _ h
    simp [bilinear, Ne.symm h]
  · simp

theorem scalarSource_grade : scalarSource L ∈ grade L 2 :=
  Submodule.sum_mem _ fun x _ ↦ bilinear_grade L x x _

/-- The coefficient of source power 4V is one at every fixed link assignment.
The action has no room for a positive power at that degree. -/
theorem leading_source {Q E : Grassmann L} (hq : Q ∈ grade L 4) (he : E ∈ grade L 8)
    (cut : ℕ) :
    ((4 * volume L).factorial : ℂ)⁻¹ *
      berezin L (scalarSource L ^ (4 * volume L) * nilExp cut (Q+E)) = 1 := by
  have eq : scalarSource L ^ (4 * volume L) * nilExp cut (Q+E) =
      scalarSource L ^ (4 * volume L) := by
    unfold nilExp
    rw [Finset.mul_sum, Finset.sum_eq_single 0]
    · simp
    · intro n _ hn
      rw [mul_smul_comm, overfull hq he n
        (SetLike.pow_mem_graded _ (scalarSource_grade L)) (by simp only [smul_eq_mul]; omega),
        smul_zero]
    · simp
  rw [eq, scalarSource_identity]
  simpa only [smul_eq_mul, Matrix.det_one] using
    (berezin_nilExp_top L 1).symm.trans (berezin_nilExp_det L 1)

theorem charge_scalarSource : charge L (scalarSource L) = scalarSource L := by
  rw [scalarSource, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ charge_bilinear L x x _ _ ?_
  simpa only [sharp_one] using sharp_entry 1

theorem charge_frame (a : Leg L) :
    charge L (frame a) = if a.hopping then -frame a else frame a := by
  have h (x y : Site L) (M : Matrix (Fin 4) (Fin 4) ℂ) :
      charge L (bilinear L x y M) = bilinear L y x (sharp M) :=
    charge_bilinear L x y M _ (sharp_entry M)
  cases hhop : a.hopping <;>
    simp [frame, hhop, h, sharp_transport, sharp_gamma, sharp_forward,
      sharp_reverse, neg_sub]

def hopCount {L : Torus} (a : List (Leg L)) : ℕ := (a.filter Leg.hopping).length

theorem charge_product (a : List (Leg L)) :
    charge L ((a.map frame).prod) = (-1 : ℂ) ^ hopCount a • (a.map frame).prod := by
  induction a with
  | nil => simp [hopCount]
  | cons x xs ih =>
    cases hx : x.hopping <;>
      simp [map_mul, charge_frame, hx, ih, hopCount, pow_succ]

theorem charge_words {ι : Type} [Fintype ι] (c : ι → ℂ) (a : ι → List (Leg L))
    {m : ℕ} (hm : ∀ i, hopCount (a i) = m) :
    charge L (words c a) = (-1 : ℂ) ^ m • words c a := by
  rw [words, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, charge_product, hm i, smul_comm]

open scoped IsMulCommutative in
theorem scalarSource_commute {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ι → ℂ) (a : ι → List (Leg L)) (t : κ → ℂ) (b : κ → List (Leg L)) :
    Commute (scalarSource L) (words c a + words t b) := by
  unfold scalarSource
  exact Commute.sum_left _ _ _ fun i _ ↦ words_source_commute c a t b i i 1

def siteLinear (e : Equiv.Perm (Site L)) : Coordinate L →ₗ[ℂ] Coordinate L :=
  (Pi.basisFun ℂ (Gen L)).constr ℂ fun (x,a) ↦ Pi.basisFun ℂ (Gen L) (e x,a)

def relabel (e : Equiv.Perm (Site L)) : Grassmann L →ₐ[ℂ] Grassmann L :=
  ExteriorAlgebra.map (siteLinear L e)

theorem relabel_theta (e : Equiv.Perm (Site L)) (x : Site L) (a : Fin 4 ⊕ Fin 4) :
    relabel L e (theta L (x,a)) = theta L (e x,a) := by
  simp only [relabel, theta, ExteriorAlgebra.map_apply_ι, siteLinear, Module.Basis.constr_basis]

open scoped IsMulCommutative in
theorem relabel_top (e : Equiv.Perm (Site L)) :
    relabel L e ((sourceBasis L).ExteriorAlgebra Finset.univ) =
      (sourceBasis L).ExteriorAlgebra Finset.univ := by
  let d (x : Site L) := ∏ i, diagPair L x i
  have h : (sourceBasis L).ExteriorAlgebra Finset.univ =
      (bilinearAlgebra L).val (∏ x, d x) := by
    rw [← diagonal_source_top]
    change (bilinearAlgebra L).val (∏ p, rowFactor L p (Pi.basisFun ℂ (Fermion L) p)) = _
    rw [Fintype.prod_prod_type]
    congr 1
    refine Finset.prod_congr rfl fun x _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    exact Subtype.ext (rowFactor_basis L (x,i))
  rw [h]
  conv_rhs => rw [← Equiv.prod_comp e d]
  let ρ := (Fintype.equivFin (Site L)).symm
  rw [← ρ.prod_comp d, ← ρ.prod_comp (fun i ↦ d (e i))]
  simp only [← List.prod_ofFn, map_list_prod, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  change relabel L e ((bilinearAlgebra L).val (∏ j, diagPair L (ρ i) j)) =
    (bilinearAlgebra L).val (∏ j, diagPair L (e (ρ i)) j)
  simp only [← List.prod_ofFn, map_list_prod, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  change relabel L e (pair L (ρ i,.inr j) (ρ i,.inl j)) = pair L _ _
  rw [pair, map_mul, relabel_theta, relabel_theta]
  rfl

theorem relabel_berezin (e : Equiv.Perm (Site L)) (X : Grassmann L) :
    berezin L (relabel L e X) = berezin L X :=
  berezin_of_top L (siteLinear L e) (relabel_top L e) X

theorem relabel_scalar (e : Equiv.Perm (Site L)) :
    relabel L e (scalarSource L) = scalarSource L := by
  rw [scalarSource, map_sum]
  apply Fintype.sum_equiv e
  intro x
  simp only [bilinear, pair, map_sum, map_smul, map_mul, relabel_theta]

/-- The slice with four endpoint differences in E and one hopping leg out
of the two legs in Q. Coefficients may include arbitrary fixed-link weights. -/
structure Slice (ι κ : Type) where
  e : ι → ℂ
  a : ι → List (Leg L)
  q : κ → ℂ
  b : κ → List (Leg L)
  lenE : ∀ i, (a i).length = 4
  hopsE : ∀ i, hopCount (a i) = 0
  lenQ : ∀ i, (b i).length = 2
  hopsQ : ∀ i, hopCount (b i) = 1

namespace Slice

variable {L} {ι κ : Type} [Fintype ι] [Fintype κ] (s : Slice L ι κ)

def volumeWord := words s.e s.a
def curvatureWord := words s.q s.b

omit [Fintype κ] in
theorem grade_volume : s.volumeWord ∈ grade L 8 := words_grade _ _ s.lenE
omit [Fintype ι] in
theorem grade_curvature : s.curvatureWord ∈ grade L 4 := words_grade _ _ s.lenQ

omit [Fintype κ] in
theorem exchange_volume : charge L s.volumeWord = s.volumeWord := by
  simpa [volumeWord] using charge_words L s.e s.a s.hopsE

omit [Fintype ι] in
theorem exchange_curvature : charge L s.curvatureWord = -s.curvatureWord := by
  simpa [curvatureWord] using charge_words L s.q s.b s.hopsQ

theorem support {a b k : ℕ}
    (hn : berezin L (s.volumeWord ^ a * s.curvatureWord ^ b * scalarSource L ^ k) ≠ 0) :
    Even b ∧ 4 ∣ k ∧ a + b / 2 + k / 4 = volume L :=
  SimplicialScalarSupport.fixed_support s.grade_volume s.grade_curvature (scalarSource_grade L)
    (charge L) (charge_berezin L) s.exchange_volume s.exchange_curvature (charge_scalarSource L) hn

open MeasureTheory

/-- Tip exchange acts jointly on sites and on the link measure. The signs
on the two words are the orientation inputs for the chosen patch. -/
theorem tip_cancel {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → Slice L ι κ)
    (e : Equiv.Perm (Site L)) (τ : Ω ≃ᵐ Ω) (hp : MeasurePreserving τ μ μ)
    (hE : ∀ t, relabel L e (f t).volumeWord = -(f (τ t)).volumeWord)
    (hQ : ∀ t, relabel L e (f t).curvatureWord = -(f (τ t)).curvatureWord)
    {a b k : ℕ} (ho : Odd (a+b)) :
    (∫ t, berezin L ((f t).volumeWord ^ a * (f t).curvatureWord ^ b *
      scalarSource L ^ k) ∂μ) = 0 := by
  let c := fun t ↦ berezin L ((f t).volumeWord ^ a * (f t).curvatureWord ^ b *
      scalarSource L ^ k)
  have sign (t : Ω) : c t = -c (τ t) := by
    unfold c
    rw [← relabel_berezin L e]
    simp only [map_mul, map_pow, hE, hQ, relabel_scalar]
    rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
    · exact False.elim ((Nat.not_even_iff_odd.mpr ho) (ha.add hb))
    · rw [ha.neg_pow, hb.neg_pow, mul_neg, neg_mul, map_neg]
    · rw [ha.neg_pow, hb.neg_pow, neg_mul, neg_mul, map_neg]
    · exact False.elim ((Nat.not_even_iff_odd.mpr ho) (ha.add_odd hb))
  have he : (∫ t, c t ∂μ) = -(∫ t, c t ∂μ) := by
    calc
      _ = ∫ t, -c (τ t) ∂μ := integral_congr_ae (Filter.Eventually.of_forall sign)
      _ = _ := by rw [integral_neg, hp.integral_comp' c]
  exact CharZero.neg_eq_self_iff.mp he.symm

theorem seven_site {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → Slice L ι κ)
    {a b k : ℕ} (hV : volume L = 7)
    (e : Equiv.Perm (Site L)) (τ : Ω ≃ᵐ Ω) (hp : MeasurePreserving τ μ μ)
    (hE : ∀ t, relabel L e (f t).volumeWord = -(f (τ t)).volumeWord)
    (hQ : ∀ t, relabel L e (f t).curvatureWord = -(f (τ t)).curvatureWord)
    (hn : (∫ t, berezin L ((f t).volumeWord ^ a * (f t).curvatureWord ^ b *
      scalarSource L ^ k) ∂μ) ≠ 0) :
    ∃ j r : ℕ, b = 2 * j ∧ k = 4 * r ∧ a + j + r = 7 ∧ Odd (j + r) ∧ j + r ≤ 7 := by
  exact SimplicialScalarSupport.integrated_support (a := a) (b := b) (k := k)
    (E := fun t ↦ (f t).volumeWord) (Q := fun t ↦ (f t).curvatureWord)
    (B := fun _ ↦ scalarSource L) hV (fun t ↦ (f t).grade_volume)
    (fun t ↦ (f t).grade_curvature) (fun _ ↦ scalarSource_grade L)
    (charge L) (charge_berezin L) (fun t ↦ (f t).exchange_volume)
    (fun t ↦ (f t).exchange_curvature) (fun _ ↦ charge_scalarSource L)
    (fun u ↦ ∫ t, u t ∂μ) (by simp) (tip_cancel μ f e τ hp hE hQ) hn

end Slice
end
end SKEFTHawking.ADW.SimplicialSelection
