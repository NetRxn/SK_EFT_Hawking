import SKEFTHawking.ADW.FiniteGrassmannCoframe

/-!
# Sitewise Spin(4) invariance of the two chiral densities

The barred and unbarred fields are independent Grassmann generators.
The dagger acts on the Dirac matrix alone. Each diagonal block gives a
separate invariant at every site, without any assumption on the action.
-/

namespace SKEFTHawking.ADW.TipGauge
open FiniteGrassmannCoframe Matrix
noncomputable section

variable (L : Torus) (U : Site L → Spin4)

/-- The two field substitutions on the basis of the degree-one space. -/
def gaugeLinear : Coordinate L →ₗ[ℂ] Coordinate L :=
  (Pi.basisFun ℂ (Gen L)).constr ℂ fun (x,a) ↦
    match a with
    | .inl i => ∑ j, dirac (U x) i j • Pi.basisFun ℂ (Gen L) (x, Sum.inl j)
    | .inr i => ∑ j, (dirac (U x))ᴴ j i • Pi.basisFun ℂ (Gen L) (x, Sum.inr j)

/-- Exterior extension of the sitewise change of fields. -/
def gauge : Grassmann L →ₐ[ℂ] Grassmann L := ExteriorAlgebra.map (gaugeLinear L U)

theorem gauge_psi (x : Site L) (i : Fin 4) :
    gauge L U (psi L x i) = ∑ j, dirac (U x) i j • psi L x j := by
  simp only [gauge, psi, theta, ExteriorAlgebra.map_apply_ι, gaugeLinear,
    Module.Basis.constr_basis, map_sum, map_smul]

theorem gauge_barpsi (x : Site L) (i : Fin 4) :
    gauge L U (barpsi L x i) = ∑ j, (dirac (U x))ᴴ j i • barpsi L x j := by
  simp only [gauge, barpsi, theta, ExteriorAlgebra.map_apply_ι, gaugeLinear,
    Module.Basis.constr_basis, map_sum, map_smul]

private theorem swap_sums {G : Type} [AddCommMonoid G] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → G) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (p q : Fin 4 × Fin 4) ↦ f p.1 p.2 q.1 q.2))

/-- Pullback of a general bilinear, allowing different endpoint rotations. -/
theorem gauge_bilinear (x y : Site L) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    gauge L U (bilinear L x y A) =
      bilinear L x y ((dirac (U x))ᴴ * (A * dirac (U y))) := by
  change gauge L U (∑ i, ∑ j, A i j • (barpsi L x i * psi L y j)) =
    ∑ i, ∑ j, ((dirac (U x))ᴴ * (A * dirac (U y))) i j • (barpsi L x i * psi L y j)
  simp only [map_sum, map_smul, map_mul, gauge_barpsi, gauge_psi, Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul,
    Matrix.mul_apply, Finset.sum_smul]
  rw [swap_sums]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  ring

private theorem block_commute (u : Spin4) (a b : ℂ) :
    diagonal ![a,a,b,b] * dirac u = dirac u * diagonal ![a,a,b,b] := by
  have hl (i : Fin 2) : ![a,a,b,b] (diracIndex (.inl i)) = a := by fin_cases i <;> rfl
  have hr (i : Fin 2) : ![a,a,b,b] (diracIndex (.inr i)) = b := by fin_cases i <;> rfl
  ext i j
  rw [diagonal_mul, mul_diagonal]
  obtain ⟨i,rfl⟩ := diracIndex.surjective i
  obtain ⟨j,rfl⟩ := diracIndex.surjective j
  cases i <;> cases j <;> simp [hl, hr, dirac, reindex_apply, mul_comm]

/-- The two chiral projectors correspond to weights (1,0) and (0,1). -/
theorem fixes_blocks (x : Site L) (a b : ℂ) :
    gauge L U (bilinear L x x (diagonal ![a,a,b,b])) =
      bilinear L x x (diagonal ![a,a,b,b]) := by
  rw [gauge_bilinear, block_commute, ← Matrix.mul_assoc,
    mul_eq_one_comm.mp (dirac_unitary (U x)), Matrix.one_mul]

/-- The upper chiral density is invariant under sitewise Spin(4). -/
theorem fixes_left (x : Site L) :
    gauge L U (barpsi L x 0 * psi L x 0 + barpsi L x 1 * psi L x 1) =
      barpsi L x 0 * psi L x 0 + barpsi L x 1 * psi L x 1 := by
  simpa [bilinear, Fin.sum_univ_four, diagonal_apply, pair, barpsi, psi] using
    fixes_blocks L U x 1 0

/-- The lower chiral density is invariant under sitewise Spin(4). -/
theorem fixes_right (x : Site L) :
    gauge L U (barpsi L x 2 * psi L x 2 + barpsi L x 3 * psi L x 3) =
      barpsi L x 2 * psi L x 2 + barpsi L x 3 * psi L x 3 := by
  simpa [bilinear, Fin.sum_univ_four, diagonal_apply, pair, barpsi, psi] using
    fixes_blocks L U x 0 1

end
end SKEFTHawking.ADW.TipGauge
