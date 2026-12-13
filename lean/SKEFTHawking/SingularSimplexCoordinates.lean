import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Finite coordinates for singular simplices

Mathlib's singular simplices use finitely supported weights. The affine subdivision
complex uses the subtype of nonnegative coordinate vectors with sum one. On a finite
index set the weight embedding identifies these models, naturally in every simplex map.
-/

open CategoryTheory Opposite Convexity

namespace SKEFTHawking

universe u

/-- Read the finitely supported weights as a vector of barycentric coordinates. -/
noncomputable def simplexCoordinates (ι : Type) [Fintype ι] :
    StdSimplex ℝ ι ≃ₜ stdSimplex ℝ ι :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [StdSimplex.range_toFun_comp_weights, stdSimplex_eq_inter]))

/-- Both simplex maps sum the weights in each fiber of the index map. -/
theorem simplexCoordinates_map {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ)
    (x : StdSimplex ℝ ι) :
    simplexCoordinates κ (StdSimplex.map f x) = stdSimplex.map f (simplexCoordinates ι x) := by
  classical
  ext k
  change (StdSimplex.map f x).weights k = FunOnFinite.linearMap ℝ ℝ f x.weights k
  rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum,
    Finset.sum_apply, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  simp [Finsupp.single_apply, eq_comm]

/-- The standard singular simplex equivalence in finite barycentric coordinates. -/
noncomputable def _root_.TopCat.toSSetObjEquivStd (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ) :
    (TopCat.toSSet.obj X).obj n ≃ C(stdSimplex ℝ (Fin (n.unop.len + 1)), X) :=
  (X.toSSetObjEquiv n).trans ((simplexCoordinates _).continuousMapCongr (.refl _))

/-- The coordinate equivalence commutes with all simplicial operators, including faces. -/
theorem toSSetObjEquivStd_naturality {X : TopCat.{u}} {n m : SimplexCategory} (f : n ⟶ m)
    (σ : (TopCat.toSSet.obj X).obj (op m)) :
    X.toSSetObjEquivStd (op n) ((TopCat.toSSet.obj X).map f.op σ) =
      (X.toSSetObjEquivStd (op m) σ).comp ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩ := by
  ext t
  change X.toSSetObjEquiv (op m) σ (StdSimplex.map f ((simplexCoordinates _).symm t)) =
    X.toSSetObjEquiv (op m) σ ((simplexCoordinates _).symm (stdSimplex.map f t))
  apply congrArg
  apply (simplexCoordinates _).injective
  rw [simplexCoordinates_map, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- Changing coordinates preserves the image used in support and subordination conditions. -/
theorem range_toSSetObjEquivStd {X : TopCat.{u}} {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj X).obj n) :
    Set.range (X.toSSetObjEquivStd n σ) = Set.range (X.toSSetObjEquiv n σ) :=
  (simplexCoordinates _).symm.surjective.range_comp (X.toSSetObjEquiv n σ)

end SKEFTHawking
