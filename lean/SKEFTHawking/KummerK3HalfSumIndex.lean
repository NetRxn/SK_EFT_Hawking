import SKEFTHawking.KummerK3E1Repair

/-!
# The doubled Kummer family from integral half-sums

If independent binary words lift to integral combinations divisible by two, the resulting
half-classes generate distinct cosets for distinct binary choices.
The determinant of the doubled geometric Gram bounds the number of cosets from above.
These estimates meet at eleven words. The geometric classes, their pairings and the
divisibility witnesses on the weld remain inputs at one fixed primitive orientation.
-/

namespace SKEFTHawking.KummerK3HalfSumIndex

open SKEFTHawking.SingularCohomologyInt
open SKEFTHawking.SingularHomologyInt
open SKEFTHawking.IntersectionDetFullRankFamily
open SKEFTHawking.IntersectionIndexFullRankFamily
open SKEFTHawking.IntOrientationPrimitive
open SKEFTHawking.KummerK3E1Package
open scoped SKEFTHawking.KummerK3E1Package
open SKEFTHawking.KummerWeld (KummerK3)
open SKEFTHawking.KummerK7Opener (KummerK3top)
open SKEFTHawking.KummerK3E1Repair

section HalfSums

variable {M : Type*} [AddCommGroup M] {n m : ℕ}
  {v : Fin n → M} {w : Fin m → Fin n → ℤ} {a : Fin m → M}

/-- If a combination of half-classes lands in the original span, each entry of the
corresponding combination of words is even. -/
private theorem even_combination_of_mem (hli : LinearIndependent ℤ v)
    (ha : ∀ i, (2 : ℤ) • a i = Fintype.linearCombination ℤ v (w i))
    (d : Fin m → ℤ)
    (hd : Fintype.linearCombination ℤ a d ∈ Submodule.span ℤ (Set.range v)) :
    ∃ c : Fin n → ℤ, Fintype.linearCombination ℤ w d = (2 : ℤ) • c := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hd
  change Fintype.linearCombination ℤ v c = _ at hc
  refine ⟨c, linearIndependent_iff_injective_fintypeLinearCombination.mp hli ?_⟩
  rw [map_smul, hc, Fintype.linearCombination_apply ℤ w, map_sum,
    Fintype.linearCombination_apply ℤ a, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, ← ha i, smul_comm]

/-- Distinct binary choices of the half-classes give distinct cosets. -/
theorem halfSum_injective (hli : LinearIndependent ℤ v)
    (ha : ∀ i, (2 : ℤ) • a i = Fintype.linearCombination ℤ v (w i))
    (hw : LinearIndependent (ZMod 2) (fun i j ↦ (w i j : ZMod 2))) :
    Function.Injective (fun x : Fin m → ZMod 2 ↦
      (Submodule.Quotient.mk (Fintype.linearCombination ℤ a (fun i ↦ (x i).val)) :
        M ⧸ Submodule.span ℤ (Set.range v))) := by
  intro x y h
  have hd := (Submodule.Quotient.eq (Submodule.span ℤ (Set.range v))).mp h
  rw [← map_sub] at hd
  obtain ⟨c, hc⟩ := even_combination_of_mem hli ha _ hd
  apply sub_eq_zero.mp
  apply linearIndependent_iff_injective_fintypeLinearCombination.mp hw
  rw [map_zero]
  funext j
  have hj := congrArg (fun b : Fin n → ℤ ↦ (b j : ZMod 2)) hc
  have htwo : (2 : ZMod 2) = 0 := by decide
  simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
    ZMod.natCast_zmod_val, Int.cast_ofNat, htwo, zero_mul] at hj
  simpa only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, Pi.zero_apply] using hj

end HalfSums

/-- The square of the index divides the absolute Gram determinant, even without a
unimodularity hypothesis on the ambient intersection pairing. -/
theorem index_sq_dvd_det {X : TopCat} (fc : IntFundamentalClass X) (B : IntH2Basis X)
    {n : ℕ} (h : B.rank = n) (v : Fin n → Cohomology X 2)
    (G : Matrix (Fin n) (Fin n) ℤ) (hG : ∀ i j, interFormInt fc (v i) (v j) = G i j)
    (hli : LinearIndependent ℤ v) :
    Nat.card (Cohomology X 2 ⧸ Submodule.span ℤ (Set.range v)) ^ 2 ∣ G.det.natAbs := by
  rw [← natAbs_det_coordMatrix_eq_index B h v hli, ← det_coordMatrix_sq_mul fc B h v G hG,
    Int.natAbs_mul, Int.natAbs_pow]
  exact dvd_mul_right _ _

/-- A full-rank family of absolute Gram determinant `(2^m)^2` has index exactly `2^m`
if `m` independent words admit integral half-classes. Nonzero determinant first implies
finiteness of the quotient, needed for the cardinal lower bound. -/
theorem index_eq_of_halfSums {X : TopCat} (fc : IntFundamentalClass X) (B : IntH2Basis X)
    {n m : ℕ} (h : B.rank = n) (v : Fin n → Cohomology X 2)
    (G : Matrix (Fin n) (Fin n) ℤ) (hG : ∀ i j, interFormInt fc (v i) (v j) = G i j)
    (hli : LinearIndependent ℤ v) (hdet : G.det.natAbs = (2 ^ m) ^ 2)
    (a : Fin m → Cohomology X 2) (w : Fin m → Fin n → ℤ)
    (ha : ∀ i, (2 : ℤ) • a i = Fintype.linearCombination ℤ v (w i))
    (hw : LinearIndependent (ZMod 2) (fun i j ↦ (w i j : ZMod 2))) :
    Nat.card (Cohomology X 2 ⧸ Submodule.span ℤ (Set.range v)) = 2 ^ m := by
  have hd := index_sq_dvd_det fc B h v G hG hli
  rw [hdet] at hd
  have hpos : 0 < (2 ^ m : ℕ) ^ 2 := by positivity
  refine le_antisymm ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    (Nat.le_of_dvd hpos hd)) ?_
  have hne := ne_zero_of_dvd_ne_zero hpos.ne' hd
  have : Finite (Cohomology X 2 ⧸ Submodule.span ℤ (Set.range v)) :=
    Nat.finite_of_card_ne_zero (fun hz ↦ hne (by rw [hz]; norm_num))
  have hlo := Nat.card_le_card_of_injective _ (halfSum_injective hli ha hw)
  rwa [Nat.card_fun, Nat.card_zmod, Nat.card_fin] at hlo

/-- E1 atoms from the geometric `⟨2ε⟩¹⁶ ⊕ 3H(2)` family and eleven integral half-sums.
The pairings are required at the supplied primitive orientation alone. -/
theorem nonempty_kummerK3E1Atoms_of_geoHalfSums (op : IntOrientationPrim KummerK3)
    (ε : Fin 16 → ℤ) (hε : ∀ c, ε c = 1 ∨ ε c = -1)
    (v : Fin 22 → Cohomology KummerK3top 2)
    (hv : ∀ i j, interFormInt (intFundamentalClassOfIntOrientation op.toIntOrientation)
      (v i) (v j) = kummerSubFormGeo ε i j)
    (hli : LinearIndependent ℤ v)
    (a : Fin 11 → Cohomology KummerK3top 2) (w : Fin 11 → Fin 22 → ℤ)
    (ha : ∀ i, (2 : ℤ) • a i = ∑ j, w i j • v j)
    (hw : LinearIndependent (ZMod 2) (fun i j ↦ (w i j : ZMod 2))) :
    Nonempty KummerK3E1Atoms := by
  apply nonempty_kummerK3E1Atoms_of_geoKummerFamily op.toIntOrientation ε hε v hv hli
  refine index_eq_of_halfSums _ kummerK3IntH2Basis kummerK3IntH2Basis_rank v
    (kummerSubFormGeo ε) hv hli ?_ a w ha hw
  rcases kummerSubFormGeo_det ε hε with hd | hd <;> rw [hd] <;> norm_num

/-- The five affine generators (constant one and four coordinate functions) on the
exceptional block, followed by six mixed words with separate torus coordinates.
`label` lets the geometric numbering of the sixteen fixed points determine their binary
labels. The six exceptional parts are arbitrary here only for the independence proof. -/
def geoWords (label : Fin 16 ≃ (Fin 4 → ZMod 2)) (u : Fin 6 → Fin 16 → ℤ) :
    Fin 11 → Fin 22 → ℤ :=
  Fin.append
    (fun i : Fin 5 ↦ Fin.append
      (fun j : Fin 16 ↦ Fin.cons (1 : ℤ) (fun k : Fin 4 ↦ ((label j k).val : ℤ)) i)
      (0 : Fin 6 → ℤ))
    (fun i : Fin 6 ↦ Fin.append (u i) (Pi.single i 1))

/-- The torus pivots detect the six mixed coefficients. Evaluation at the origin
and the four unit vectors then detects all five affine coefficients. -/
theorem geoWords_linearIndependent (label : Fin 16 ≃ (Fin 4 → ZMod 2))
    (u : Fin 6 → Fin 16 → ℤ) :
    LinearIndependent (ZMod 2) (fun i j ↦ (geoWords label u i j : ZMod 2)) := by
  rw [Fintype.linearIndependent_iff]
  intro d hd
  rw [Fin.sum_univ_add (a := 5) (b := 6)] at hd
  have ht (k : Fin 6) : d (Fin.natAdd 5 k) = 0 := by
    have hk := congrFun hd (Fin.natAdd 16 k)
    simpa [Finset.sum_apply, geoWords, Pi.single_apply, mul_ite] using hk
  have he (x : Fin 4 → ZMod 2) :
      d (Fin.castAdd 6 (0 : Fin 5)) + ∑ k : Fin 4, d (Fin.castAdd 6 k.succ) * x k = 0 := by
    have hx := congrFun hd (Fin.castAdd 6 (label.symm x))
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ht, zero_mul,
      Finset.sum_const_zero, add_zero, Pi.zero_apply] at hx
    rw [Fin.sum_univ_succ] at hx
    simpa only [geoWords, Fin.append_left, Fin.cons_zero, Fin.cons_succ,
      Equiv.apply_symm_apply, Int.cast_one, mul_one, Int.cast_natCast,
      ZMod.natCast_zmod_val] using hx
  have h0 : d (Fin.castAdd 6 (0 : Fin 5)) = 0 := by simpa using he 0
  refine Fin.addCases (m := 5) (n := 6) (Fin.cases h0 ?_) ht
  intro i
  have hi := he (Pi.single i 1)
  rw [h0, zero_add] at hi
  simpa [Pi.single_apply, mul_ite] using hi

/-- It suffices to realize five exceptional half-sums and six mixed half-sums.
The geometry must supply the doubled Gram, independence of the integral family and
divisibility by two of each displayed combination. The mixed exceptional terms `u`
must be chosen to make this divisibility true. Independence alone cannot ensure it. -/
theorem nonempty_kummerK3E1Atoms_of_affineMixedHalfSums (op : IntOrientationPrim KummerK3)
    (ε : Fin 16 → ℤ) (hε : ∀ c, ε c = 1 ∨ ε c = -1)
    (v : Fin 22 → Cohomology KummerK3top 2)
    (hv : ∀ i j, interFormInt (intFundamentalClassOfIntOrientation op.toIntOrientation)
      (v i) (v j) = kummerSubFormGeo ε i j)
    (hli : LinearIndependent ℤ v)
    (label : Fin 16 ≃ (Fin 4 → ZMod 2)) (u : Fin 6 → Fin 16 → ℤ)
    (ha : ∀ i, ∃ a : Cohomology KummerK3top 2,
      (2 : ℤ) • a = ∑ j, geoWords label u i j • v j) :
    Nonempty KummerK3E1Atoms := by
  choose a ha using ha
  exact nonempty_kummerK3E1Atoms_of_geoHalfSums op ε hε v hv hli a (geoWords label u) ha
    (geoWords_linearIndependent label u)

end SKEFTHawking.KummerK3HalfSumIndex
