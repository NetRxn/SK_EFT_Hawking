import SKEFTHawking.ADW.FiniteGrassmannDiracBerezin

/-!
# Recovery of the top homogeneous Berezin word

The ordered exterior basis has exactly one word of maximal degree. Its
coordinate is the repository's Berezin functional.
-/

namespace SKEFTHawking.ADW.SiteFactor
open FiniteGrassmannCoframe FiniteGrassmannDiracBerezin

/-- A homogeneous word of maximal exterior degree is recovered from its Berezin coefficient. -/
theorem top_component (L : Torus) {g : Grassmann L} (hg : g ∈ grade L (volume L * 8)) :
    g = berezin L g • (sourceBasis L).ExteriorAlgebra Finset.univ := by
  classical
  apply (sourceBasis L).ExteriorAlgebra.repr.injective
  apply Finsupp.ext
  intro s
  by_cases hs : s = Finset.univ
  · subst s
    simp [berezin, Module.Basis.coord_apply]
  have hdegree : volume L * 8 ≠ s.card := by
    exact (show s.card < volume L * 8 by simpa using (s.card_lt_iff_ne_univ).2 hs).ne'
  have hzero : (sourceBasis L).ExteriorAlgebra.repr g s = 0 := by
    rw [Module.Basis.ExteriorAlgebra, Module.Basis.repr_reindex_apply,
      Set.powersetCard.prodEquiv_symm_apply]
    exact DirectSum.IsInternal.collectedBasis_repr_of_mem_ne _ _ hdegree hg
  simp [hzero, Ne.symm hs]

/-- The maximal exterior degree at one site is eight. -/
theorem top_component_oneSite {g : Grassmann oneSite} (hg : g ∈ grade oneSite 8) :
    g = berezin oneSite g • (sourceBasis oneSite).ExteriorAlgebra Finset.univ := by
  apply top_component
  have hvol : volume oneSite = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨0, fun _ => Subsingleton.elim _ _⟩
  simpa [hvol] using hg

end SKEFTHawking.ADW.SiteFactor
