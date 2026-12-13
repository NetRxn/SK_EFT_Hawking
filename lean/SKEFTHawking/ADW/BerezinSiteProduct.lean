import SKEFTHawking.ADW.BerezinTopComponent
import SKEFTHawking.ADW.BerezinSiteInclusion
import SKEFTHawking.ADW.BerezinSiteDegree

/-!
# Site factorization with a saturated insertion

A finite word of on-site matrix bilinears may have repeated occurrences
and arbitrary order. Insert the four diagonal pairs at every site in S.
A nonzero Berezin coefficient requires zero further occurrences at those
sites and exactly four at each remaining site. In that case the coefficient
is the product of the one-site coefficients, with the source orientation.

The matrices are arbitrary at fixed external data. No factorization of an
external measure is assumed or inferred. In particular a shared link may
enter the matrices at both endpoints. A bilinear with its two generators
at different sites is outside this result.
-/

namespace SKEFTHawking.ADW.SiteFactor
open FiniteGrassmannCoframe FiniteGrassmannDiracBerezin SharedPlane
open scoped IsMulCommutative
noncomputable section
variable {L : Torus} {ι : Type}

abbrev Coefficient := Matrix (Fin 4) (Fin 4) ℂ

/-- A bilinear with both generators at the indicated site. -/
def entry (x : Site L) (M : Coefficient) : bilinearAlgebra L :=
  ⟨bilinear L x x M, bilinear_mem L x x M⟩

/-- Distinct indices keep repeated occurrences, even with equal coefficient matrices. -/
def atSite (t : Finset ι) (p : ι → Site L) (x : Site L) : Finset ι :=
  t.filter (fun i ↦ p i = x)

def onBlock (t : Finset ι) (M : ι → Coefficient) : Grassmann oneSite :=
  ((∏ i ∈ t, entry (L := oneSite) 0 (M i) : bilinearAlgebra oneSite) : Grassmann oneSite)

theorem onBlock_grade (t : Finset ι) (M : ι → Coefficient) :
    onBlock t M ∈ grade oneSite (2 * t.card) := by
  simpa only [onBlock, pow_one, Finset.sum_const, smul_eq_mul, mul_one] using
    weighted_product_grade oneSite t (fun i ↦ entry 0 (M i)) (fun _ ↦ 1)
      (fun i _ ↦ bilinear_grade _ _ _ _)

def Balanced (S : Finset (Site L)) (t : Finset ι) (p : ι → Site L) : Prop :=
  ∀ x, (atSite t p x).card = if x ∈ S then 0 else 4

private theorem product_transport (f : Grassmann oneSite →ₐ[ℂ] Grassmann L)
    (x : Site L) (hf : ∀ B : Coefficient, f (bilinear oneSite 0 0 B) = bilinear L x x B)
    (t : Finset ι) (M : ι → Coefficient) :
    f (onBlock t M) = (bilinearAlgebra L).val (∏ i ∈ t, entry x (M i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [onBlock]
  | @insert i t hi ih =>
    change f ((bilinearAlgebra oneSite).val (∏ j ∈ insert i t, entry 0 (M j))) = _
    rw [Finset.prod_insert hi, Finset.prod_insert hi, map_mul, map_mul, map_mul, ← ih]
    change f (bilinear oneSite 0 0 (M i)) * _ = bilinear L x x (M i) * _
    rw [hf]
    rfl

private theorem product_scale (y : Site L) (z : ℂ)
    (t : Finset ι) (p : ι → Site L) (M : ι → Coefficient) :
    rescale L y z ((bilinearAlgebra L).val (∏ i ∈ t, entry (p i) (M i))) =
      z ^ (2 * (atSite t p y).card) • (bilinearAlgebra L).val (∏ i ∈ t, entry (p i) (M i)) := by
  rw [rescale_prod L y z t (fun i ↦ entry (p i) (M i)) (fun i ↦ if p i = y then z ^ 2 else 1)
    (fun i _ ↦ by
      simp only [eq_comm (a := p i)]
      exact rescale_bilinear L y z (p i) (M i))]
  rw [← Finset.prod_filter, Finset.prod_const, ← pow_mul]
  rfl

/-- Four factors at one site give precisely the one-site coefficient
times its ordered source word, with no reordering sign. -/
theorem four_entries (x : Site L) (t : Finset ι) (M : ι → Coefficient) (ht : t.card = 4) :
    ∏ i ∈ t, entry x (M i) = berezin oneSite (onBlock t M) • localWord x := by
  have h := onBlock_grade t M
  rw [ht] at h
  apply inclusion_injective L
  rw [← product_transport (plant L x) x (plant_bilinear L x) t M]
  conv_lhs => rw [top_component_oneSite h, map_smul, plant_top]
  rw [map_smul]
  rfl

/-- Group the independent occurrences by site and complete precisely the
complement of the inserted word. -/
theorem balanced_product (S : Finset (Site L)) (t : Finset ι) (p : ι → Site L)
    (M : ι → Coefficient) (hb : Balanced S t p) :
    berezin L (probe S * (bilinearAlgebra L).val (∏ i ∈ t, entry (p i) (M i))) =
      ∏ x ∈ Sᶜ, berezin oneSite (onBlock (atSite t p x) M) := by
  have hp : ∀ i ∈ t, p i ∈ Sᶜ := by
    intro i hi
    rw [Finset.mem_compl]
    intro he
    have hz : (atSite t p (p i)).card = 0 := by rw [hb _, if_pos he]
    have hi' : i ∈ atSite t p (p i) := Finset.mem_filter.mpr ⟨hi, rfl⟩
    exact (Finset.card_pos.mpr ⟨i, hi'⟩).ne' hz
  have e : (∏ i ∈ t, entry (p i) (M i)) =
      ∏ x ∈ Sᶜ, berezin oneSite (onBlock (atSite t p x) M) • localWord x := by
    rw [← Finset.prod_fiberwise_of_maps_to hp]
    apply Finset.prod_congr rfl
    intro x hx
    rw [← four_entries x (atSite t p x) M (by rw [hb _, if_neg (Finset.mem_compl.mp hx)])]
    apply Finset.prod_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [e, Finset.prod_smul, map_smul, mul_smul_comm, map_smul, ← probe, complementary,
    full, berezin_top, smul_eq_mul, mul_one]

/-- When the four local factors are already grouped by site, there is no
dependence on how the finite sites are enumerated. -/
theorem grouped_product (S : Finset (Site L)) (M : Site L → Fin 4 → Coefficient) :
    berezin L (probe S * (bilinearAlgebra L).val (∏ x ∈ Sᶜ, ∏ i, entry x (M x i))) =
      ∏ x ∈ Sᶜ, berezin oneSite (onBlock Finset.univ (M x)) := by
  have h (x : Site L) := four_entries x Finset.univ (M x) (by simp)
  simp_rw [h]
  rw [Finset.prod_smul, map_smul, mul_smul_comm, map_smul, ← probe, complementary,
    full, berezin_top, smul_eq_mul, mul_one]

/-- Scale a single site. The saturated probe contributes degree eight
there and each remaining local bilinear contributes two. -/
theorem nonzero_balanced (S : Finset (Site L)) (t : Finset ι) (p : ι → Site L)
    (M : ι → Coefficient)
    (h : berezin L (probe S * (bilinearAlgebra L).val (∏ i ∈ t, entry (p i) (M i))) ≠ 0) :
    Balanced S t p := by
  intro y
  let n := (if y ∈ S then 8 else 0) + 2 * (atSite t p y).card
  have he : n = 8 := by
    apply site_degree_eq_eight L y h
    rw [map_mul, rescale_probe, product_scale, smul_mul_smul_comm]
    unfold n
    rw [pow_add]
    by_cases hy : y ∈ S <;> simp [hy]
  unfold n at he
  split <;> split at he <;> first | omega | contradiction
instance balancedDecidable (S : Finset (Site L)) (t : Finset ι) (p : ι → Site L) :
    Decidable (Balanced S t p) := by
  unfold Balanced
  infer_instance

/-- Exact coefficient for a product of local bilinears in arbitrary input
order. Four occurrences must hit each unsaturated site and none may hit
the probe. Balance alone does not guarantee a nonzero local coefficient. -/
theorem factorization (S : Finset (Site L)) (t : Finset ι) (p : ι → Site L)
    (M : ι → Coefficient) :
    berezin L (probe S * (bilinearAlgebra L).val (∏ i ∈ t, entry (p i) (M i))) =
      if Balanced S t p then ∏ x ∈ Sᶜ, berezin oneSite (onBlock (atSite t p x) M) else 0 := by
  split
  · exact balanced_product S t p M ‹_›
  · exact not_ne_iff.mp (mt (nonzero_balanced S t p M) ‹_›)

private theorem diagonal_entry (x : Site L) (i : Fin 4) :
    entry x (Matrix.single i i 1) = rowFactor L (x,i) (Pi.basisFun ℂ (Fermion L) (x,i)) := by
  apply Subtype.ext
  change bilinear L x x (Matrix.single i i 1) = _
  rw [rowFactor_basis]
  simp [bilinear, Matrix.single_apply, ite_and]

/-- Independent diagonal sources fill the complement with the positive
orientation, even when the probe contains several sites. -/
theorem diagonal_control (S : Finset (Site L)) :
    berezin L (probe S * (bilinearAlgebra L).val
      (∏ x ∈ Sᶜ, ∏ i : Fin 4, entry x (Matrix.single i i 1))) = 1 := by
  simp_rw [diagonal_entry]
  change berezin L (probe S * probe Sᶜ) = 1
  rw [complementary, full, berezin_top]

/-- Repeating a single diagonal direction satisfies the local count
but annihilates the coefficient. -/
theorem repeated_control (i : Fin 4) :
    berezin oneSite (onBlock (Finset.univ : Finset (Fin 4))
      (fun _ ↦ Matrix.single i i 1)) = 0 := by
  unfold onBlock
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, diagonal_entry]
  have h (r : bilinearAlgebra oneSite) (hr : r ^ 2 = 0) : r ^ 4 = 0 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr, zero_pow (by decide)]
  rw [h _ (rowFactor_square _ _ _)]
  exact map_zero _

end
end SKEFTHawking.ADW.SiteFactor
