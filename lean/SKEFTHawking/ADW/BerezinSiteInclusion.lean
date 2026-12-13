import SKEFTHawking.ADW.SharedPlane

/-!
# Inclusion of a one-site Grassmann algebra

The inclusion sends each named generator to the corresponding generator at a
chosen torus site. It preserves the matrix bilinear and sends the ordered
one-site top word to the four diagonal pairs at that site.
-/

namespace SKEFTHawking.ADW.SiteFactor

open FiniteGrassmannCoframe FiniteGrassmannDiracBerezin
open scoped IsMulCommutative

noncomputable section

private def plantLinear (L : Torus) (x : Site L) : Coordinate oneSite →ₗ[ℂ] Coordinate L :=
  (Pi.basisFun ℂ (Gen oneSite)).constr ℂ fun a ↦ Pi.basisFun ℂ (Gen L) (x, a.2)

/-- Include the one-site Grassmann algebra at the chosen site. -/
def plant (L : Torus) (x : Site L) : Grassmann oneSite →ₐ[ℂ] Grassmann L :=
  ExteriorAlgebra.map (plantLinear L x)

/-- The local generator label is retained at the chosen site. -/
theorem plant_theta (L : Torus) (x : Site L) (a : Gen oneSite) :
    plant L x (theta oneSite a) = theta L (x, a.2) := by
  simp only [plant, theta, ExteriorAlgebra.map_apply_ι, plantLinear, Module.Basis.constr_basis]

/-- Every one-site matrix bilinear becomes the corresponding on-site bilinear. -/
theorem plant_bilinear (L : Torus) (x : Site L) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    plant L x (bilinear oneSite 0 0 A) = bilinear L x x A := by
  simp only [bilinear, pair, map_sum, map_smul, map_mul, plant_theta]

/-- The source orientation gives the complete local diagonal word with positive sign. -/
theorem plant_top (L : Torus) (x : Site L) :
    plant L x ((sourceBasis oneSite).ExteriorAlgebra Finset.univ) =
      (SharedPlane.localWord x : Grassmann L) := by
  classical
  have huniv : (Finset.univ : Finset (Site oneSite)) = {0} := by
    ext y
    simp [Subsingleton.elim y (0 : Site oneSite)]
  rw [← SharedPlane.full, huniv, SharedPlane.probe, Finset.prod_singleton]
  change plant L x ((bilinearAlgebra oneSite).val
    (∏ i : Fin 4, rowFactor oneSite (0, i) (Pi.basisFun ℂ (Fermion oneSite) (0, i)))) =
      (bilinearAlgebra L).val
        (∏ i : Fin 4, rowFactor L (x, i) (Pi.basisFun ℂ (Fermion L) (x, i)))
  simp only [← List.prod_ofFn, map_list_prod, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  change plant L x (rowFactor oneSite (0, i) (Pi.basisFun ℂ (Fermion oneSite) (0, i))) =
    (rowFactor L (x, i) (Pi.basisFun ℂ (Fermion L) (x, i)) : Grassmann L)
  simp only [rowFactor_basis, pair, map_mul, plant_theta]

/-- Restriction to the chosen site's generator coordinates is a left inverse. -/
theorem plant_injective (L : Torus) (x : Site L) : Function.Injective (plant L x) := by
  let f : Gen oneSite → Gen L := fun a ↦ (x, a.2)
  have hf : Function.Injective f := by
    intro a b h
    exact Prod.ext (Subsingleton.elim _ _) (congrArg (fun c : Gen L ↦ c.2) h)
  let p := LinearMap.funLeft ℂ ℂ f
  have hp : p.comp (plantLinear L x) = LinearMap.id := by
    apply (Pi.basisFun ℂ (Gen oneSite)).ext
    intro a
    simp only [LinearMap.comp_apply, LinearMap.id_apply, plantLinear, Module.Basis.constr_basis]
    funext b
    change Pi.basisFun ℂ (Gen L) (f a) (f b) = Pi.basisFun ℂ (Gen oneSite) a b
    simp only [Pi.basisFun_apply, Pi.single_apply, hf.eq_iff]
  have h : (ExteriorAlgebra.map p).comp (plant L x) = AlgHom.id ℂ (Grassmann oneSite) := by
    rw [plant, ExteriorAlgebra.map_comp_map, hp, ExteriorAlgebra.map_id]
  exact (show Function.LeftInverse (ExteriorAlgebra.map p) (plant L x) from
    fun z ↦ DFunLike.congr_fun h z).injective

end

end SKEFTHawking.ADW.SiteFactor
