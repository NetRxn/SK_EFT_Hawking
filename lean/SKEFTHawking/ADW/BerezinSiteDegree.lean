import SKEFTHawking.ADW.SharedPlane

/-!
# The degree selected at one site by finite Berezin integration

Rescaling both species at one site multiplies the ordered top coefficient by the
eighth power of the scale. Consequently a scaling eigenvector can contribute to
that coefficient only in site degree eight. This is a necessary condition.
-/

namespace SKEFTHawking.ADW.SiteFactor
open FiniteGrassmannCoframe FiniteGrassmannDiracBerezin SharedPlane
open scoped IsMulCommutative
noncomputable section

variable (L : Torus) (y : Site L) (z : ℂ)

/-- Multiply the eight coordinate vectors at site `y` by `z`, fixing all others. -/
def rescaleLinear : Coordinate L →ₗ[ℂ] Coordinate L :=
  (Pi.basisFun ℂ (Gen L)).constr ℂ fun p ↦
    (if y = p.1 then z else 1) • Pi.basisFun ℂ (Gen L) p

/-- Exterior extension of the site rescaling, including the singular case `z = 0`. -/
def rescale : Grassmann L →ₐ[ℂ] Grassmann L := ExteriorAlgebra.map (rescaleLinear L y z)

theorem rescale_theta (p : Gen L) :
    rescale L y z (theta L p) = (if y = p.1 then z else 1) • theta L p := by
  simp only [theta, rescale, ExteriorAlgebra.map_apply_ι, rescaleLinear,
    Module.Basis.constr_basis, map_smul]

theorem rescale_pair (x : Site L) (a b : Fin 4 ⊕ Fin 4) :
    rescale L y z (pair L (x,a) (x,b)) = (if y = x then z ^ 2 else 1) • pair L (x,a) (x,b) := by
  simp only [pair, map_mul, rescale_theta, smul_mul_assoc, mul_smul_comm, smul_smul]
  by_cases h : y = x <;> simp [h, pow_two]

/-- The barred and unbarred generators carry the same scale, for any matrix. -/
theorem rescale_bilinear (x : Site L) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    rescale L y z (bilinear L x x A) = (if y = x then z ^ 2 else 1) • bilinear L x x A := by
  simp only [bilinear, map_sum, map_smul, rescale_pair, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- Accumulate the weights of commuting factors before inclusion in the exterior algebra. -/
theorem rescale_prod {ι : Type} (s : Finset ι) (f : ι → bilinearAlgebra L) (w : ι → ℂ)
    (h : ∀ i ∈ s, rescale L y z (f i) = w i • (f i : Grassmann L)) :
    rescale L y z ((bilinearAlgebra L).val (∏ i ∈ s, f i)) =
      (∏ i ∈ s, w i) • (bilinearAlgebra L).val (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' : rescale L y z ((bilinearAlgebra L).val (f i)) =
        w i • (bilinearAlgebra L).val (f i) := h i (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, map_mul, map_mul,
      hi', ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)), smul_mul_assoc, mul_smul_comm,
      smul_smul]

theorem rescale_localWord (x : Site L) :
    rescale L y z (localWord x) = (if y = x then z ^ 8 else 1) • (localWord x : Grassmann L) := by
  let f (i : Fin 4) := rowFactor L (x,i) (Pi.basisFun ℂ (Fermion L) (x,i))
  have h (i : Fin 4) (_ : i ∈ Finset.univ) :
      rescale L y z (f i) = (if y = x then z ^ 2 else 1) • (f i : Grassmann L) := by
    unfold f
    rw [rowFactor_basis]
    exact rescale_pair L y z x _ _
  have hw := rescale_prod L y z Finset.univ f (fun _ ↦ if y = x then z ^ 2 else 1) h
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hw
  have hpow : (if y = x then z ^ 2 else 1) ^ 4 = (if y = x then z ^ 8 else 1) := by
    split
    · exact (pow_mul z 2 4).symm
    · exact one_pow 4
  rw [hpow] at hw
  exact hw

theorem rescale_probe (S : Finset (Site L)) :
    rescale L y z (probe S) = (if y ∈ S then z ^ 8 else 1) • probe S := by
  unfold probe
  rw [rescale_prod L y z S localWord (fun x ↦ if y = x then z ^ 8 else 1)
    (fun x _ ↦ rescale_localWord L y z x), Finset.prod_ite_eq]

/-- Only the full exterior basis word contributes. Its weight is the product of the
eight local generator weights, in the original source orientation. -/
theorem berezin_rescale (g : Grassmann L) :
    berezin L (rescale L y z g) = z ^ 8 * berezin L g := by
  have h : (berezin L).comp (rescale L y z).toLinearMap = z ^ 8 • berezin L := by
    apply (sourceBasis L).ExteriorAlgebra.ext
    intro s
    change berezin L (rescale L y z ((sourceBasis L).ExteriorAlgebra s)) =
      z ^ 8 • berezin L ((sourceBasis L).ExteriorAlgebra s)
    by_cases he : s = Finset.univ
    · rw [he, ← full, rescale_probe, if_pos (Finset.mem_univ y), map_smul]
    have hs : s.card ≠ volume L * 8 := by
      simpa using (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr he)).ne
    let t : Set.powersetCard (Fin (volume L * 8)) s.card := ⟨s,rfl⟩
    rw [show s = t.val from rfl, ExteriorAlgebra.basis_apply_powersetCard]
    unfold ExteriorAlgebra.ιMulti_family rescale
    rw [ExteriorAlgebra.map_apply_ιMulti,
      berezin_grade_zero L (ExteriorAlgebra.ιMulti_range ℂ _ (Set.mem_range_self _)) hs,
      berezin_grade_zero L (ExteriorAlgebra.ιMulti_range ℂ _ (Set.mem_range_self _)) hs,
      smul_zero]
  exact LinearMap.congr_fun h g

/-- A nonzero integral of a rescaling eigenvector forces degree eight at this site.
Testing the single scale two suffices because its natural powers are distinct. -/
theorem site_degree_eq_eight {g : Grassmann L} {n : ℕ} (hne : berezin L g ≠ 0)
    (he : rescale L y 2 g = (2 : ℂ) ^ n • g) : n = 8 := by
  have h := berezin_rescale L y 2 g
  rw [he, map_smul, smul_eq_mul] at h
  have hp := mul_right_cancel₀ hne h
  apply (pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).injective
  exact_mod_cast hp

end
end SKEFTHawking.ADW.SiteFactor
