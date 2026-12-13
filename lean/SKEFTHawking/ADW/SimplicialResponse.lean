import SKEFTHawking.ADW.SimplicialSelection
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A scale identity for the finite simplicial action

Counting the degrees of the two words gives a finite identity for a
marked action insertion. It holds at fixed links before any integration.
The statement about positive pairings below requires a specified family
of probes. No transfer matrix or positivity of the model is asserted.
-/
namespace SKEFTHawking.ADW.SimplicialSelection

open FiniteGrassmannCoframe FiniteGrassmannDiracBerezin FiniteGrassmannEvaluation
noncomputable section
variable {L : Torus} {Q E : Grassmann L}

private theorem degree_count {d : ℕ} {X : Grassmann L} (hx : X ∈ grade L d) :
    ((volume L : ℂ) * 8 - d) * berezin L X = 0 := by
  by_cases h : d = volume L * 8
  · rw [h, Nat.cast_mul, Nat.cast_ofNat, sub_self, zero_mul]
  · rw [berezin_grade_zero L hx h, mul_zero]

/-- Weight each word by its number of independent Grassmann slots. -/
def marked (Q E : Grassmann L) : Grassmann L := (4 : ℂ) • Q + (8 : ℂ) • E

private theorem count_power (hq : Q ∈ grade L 4) (he : E ∈ grade L 8)
    (hc : Commute (Q + E) (marked Q E)) (n : ℕ)
    {d : ℕ} {X : Grassmann L} (hx : X ∈ grade L d) :
    ((volume L : ℂ) * 8 - d) * berezin L (X * (Q + E) ^ (n+1)) =
      ((n : ℂ) + 1) * berezin L (X * marked Q E * (Q + E) ^ n) := by
  induction n generalizing X d with
  | zero =>
    have h₁ := degree_count (SetLike.mul_mem_graded hx hq)
    have h₂ := degree_count (SetLike.mul_mem_graded hx he)
    simp only [Nat.cast_add, Nat.cast_ofNat] at h₁ h₂
    simp only [zero_add, pow_one, pow_zero, mul_one, marked, mul_add, mul_smul_comm,
      map_add, map_smul, smul_eq_mul, Nat.cast_zero, one_mul]
    linear_combination h₁ + h₂
  | succ n ih =>
    have h₁ := ih (SetLike.mul_mem_graded hx hq)
    have h₂ := ih (SetLike.mul_mem_graded hx he)
    simp only [Nat.cast_add, Nat.cast_ofNat] at h₁ h₂
    have hh : berezin L (X * marked Q E * (Q + E) ^ (n+1)) =
        berezin L (X * Q * marked Q E * (Q + E) ^ n) +
        berezin L (X * E * marked Q E * (Q + E) ^ n) := by
      rw [pow_succ', ← mul_assoc, mul_assoc X, ← hc.eq, ← mul_assoc, mul_add X,
        add_mul, add_mul, map_add]
    have h₃ : berezin L (X * marked Q E * (Q + E) ^ (n+1)) =
        4 * berezin L (X * Q * (Q + E) ^ (n+1)) +
        8 * berezin L (X * E * (Q + E) ^ (n+1)) := by
      simp only [marked, mul_add, mul_smul_comm, add_mul, smul_mul_assoc,
        map_add, map_smul, smul_eq_mul]
    rw [pow_succ' _ (n+1), ← mul_assoc, mul_add X, add_mul, map_add, Nat.cast_succ]
    linear_combination h₁ + h₂ - ((n : ℂ) + 1) * hh - h₃

/-- Every ordered frame word belongs to the commuting bilinear algebra. -/
theorem words_mem {ι : Type} [Fintype ι] (c : ι → ℂ) (a : ι → List (Leg L)) :
    words c a ∈ bilinearAlgebra L := by
  refine Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.smul_mem _ ?_ _
  apply Subalgebra.list_prod_mem
  intro x h
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
  unfold frame
  dsimp only
  split
  · exact Subalgebra.sub_mem _ (bilinear_mem L _ _ _) (bilinear_mem L _ _ _)
  · exact Subalgebra.smul_mem _
      (Subalgebra.sub_mem _ (bilinear_mem L _ _ _) (bilinear_mem L _ _ _)) _


/-- The finite scale identity at fixed links and zero source. -/
theorem scale_identity (hq : Q ∈ grade L 4) (he : E ∈ grade L 8)
    (hc : Commute (Q + E) (marked Q E)) :
    ((volume L : ℂ) * 8) * berezin L (nilExp (2 * volume L) (Q + E)) =
      berezin L (marked Q E * nilExp (2 * volume L) (Q + E)) := by
  let k := 2 * volume L
  have h := finite_weight hq he (k := k + 1) (by dsimp [k]; omega)
  conv_lhs => rw [← h]
  unfold nilExp
  rw [Finset.sum_range_succ', map_add, mul_add]
  have hz := degree_count (SetLike.one_mem_graded (grade L))
  simp only [Nat.cast_zero, sub_zero] at hz
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, hz, add_zero]
  rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hh := count_power hq he hc n (SetLike.one_mem_graded (grade L))
  simp only [Nat.cast_zero, sub_zero, one_mul] at hh
  rw [mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    mul_left_comm, hh, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

open scoped IsMulCommutative in
theorem words_marked_commute {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ι → ℂ) (a : ι → List (Leg L))
    (t : κ → ℂ) (b : κ → List (Leg L)) :
    Commute (words c a + words t b) (marked (words c a) (words t b)) := by
  have hq := words_mem c a
  have he := words_mem t b
  let s : bilinearAlgebra L := ⟨_, Subalgebra.add_mem _ hq he⟩
  let m : bilinearAlgebra L := ⟨marked (words c a) (words t b), Subalgebra.add_mem _
    (Subalgebra.smul_mem _ hq _) (Subalgebra.smul_mem _ he _)⟩
  exact congrArg (Subtype.val) (mul_comm s m)

/-- Two- and four-frame words meet all algebraic hypotheses of the scale identity. -/
theorem words_scale_identity {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ι → ℂ) (a : ι → List (Leg L)) (ha : ∀ i, (a i).length = 2)
    (t : κ → ℂ) (b : κ → List (Leg L)) (hb : ∀ i, (b i).length = 4) :
    let q := words c a
    let e := words t b
    ((volume L : ℂ) * 8) * berezin L (nilExp (2 * volume L) (q + e)) =
      berezin L (marked q e * nilExp (2 * volume L) (q + e)) := by
  exact scale_identity (words_grade c a ha) (words_grade t b hb) (words_marked_commute c a t b)

/-- Split off one generator without choosing monomial coordinates on higher grades. -/
theorem peel_generator {d : ℕ} {X : Grassmann L} (hx : X ∈ grade L (d + 1)) :
    ∃ r : Gen L → Grassmann L, (∀ i, r i ∈ grade L d) ∧
      X = ∑ i, theta L i * r i := by
  change X ∈ LinearMap.range (ExteriorAlgebra.ι ℂ) ^ (d + 1) at hx
  rw [pow_succ'] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · rintro _ ⟨u, rfl⟩ v hv
    let b := Pi.basisFun ℂ (Gen L)
    refine ⟨fun i ↦ (b.repr u i) • v, fun i ↦ Submodule.smul_mem _ _ hv, ?_⟩
    have h := congrArg (ExteriorAlgebra.ι ℂ) (b.sum_repr u)
    rw [map_sum] at h
    rw [← h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_mul_assoc, mul_smul_comm]
    rfl
  · rintro x y ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
    exact ⟨fun i ↦ r i + s i, fun i ↦ Submodule.add_mem _ (hr i) (hs i),
      by simp only [mul_add, Finset.sum_add_distrib]⟩

/-- A pointwise mixed factorization always exists in the full algebra.
This construction does not place the factors in opposite time halves. -/
theorem marked_split (hq : Q ∈ grade L 4) (he : E ∈ grade L 8) :
    ∃ r s : Gen L → Grassmann L, (∀ i, r i ∈ grade L 3) ∧ (∀ i, s i ∈ grade L 7) ∧
      marked Q E = (∑ i, theta L i * r i) + ∑ i, theta L i * s i := by
  obtain ⟨r, hr, h⟩ := peel_generator (d := 3) (Submodule.smul_mem _ (4 : ℂ) hq)
  obtain ⟨s, hs, k⟩ := peel_generator (d := 7) (Submodule.smul_mem _ (8 : ℂ) he)
  exact ⟨r, s, hr, hs, congrArg₂ (· + ·) h k⟩

open MeasureTheory
open scoped ComplexOrder

/-- If the marked action is a sum of mixed entries on a common family of odd
probes, a nonzero finite partition function rules out a positive semidefinite
normalized matrix with the corresponding degree-preserving diagonals.
Only the selected mixed entries need to be integrable. This obstruction applies
only when the indicated factorization is available in the proposed test space. -/
theorem no_positive_marked_pairing {ι κ Ω : Type} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] (μ : Measure Ω)
    (q e : Ω → Grassmann L) (hq : ∀ w, q w ∈ grade L 4) (he : ∀ w, e w ∈ grade L 8)
    (hc : ∀ w, Commute (q w + e w) (marked (q w) (e w)))
    (d : ι → ℕ) (hd : ∀ i, Odd (d i)) (x y : ι → Ω → Grassmann L)
    (hx : ∀ i w, x i w ∈ grade L (d i)) (hy : ∀ i w, y i w ∈ grade L (d i))
    (a b : κ → ι)
    (split : ∀ w, marked (q w) (e w) = ∑ k, x (a k) w * y (b k) w) :
    let W := fun w ↦ nilExp (2 * volume L) (q w + e w)
    let Z := ∫ w, berezin L (W w) ∂μ
    let B := fun i j w ↦ berezin L (x i w * y j w * W w)
    ∀ (_ : Z ≠ 0) (_ : ∀ k, Integrable (B (a k) (b k)) μ) (C : Matrix ι ι ℂ),
      (∀ i j, C i j = (∫ w, B i j w ∂μ) / Z) → ¬ C.PosSemidef := by
  intro W Z B hz hi C entries pos
  have zero := positive_odd_matrix_zero q e hq he d hd x y hx hy (2 * volume L)
    (fun f ↦ (∫ w, f w ∂μ) / Z) (by simp) C entries pos
  have van (k : κ) : (∫ w, B (a k) (b k) w ∂μ) = 0 := by
    have hk := entries (a k) (b k)
    rw [zero, Matrix.zero_apply] at hk
    exact (div_eq_zero_iff.mp hk.symm).resolve_right hz
  have point (w : Ω) :
      ((volume L : ℂ) * 8) * berezin L (W w) = ∑ k, B (a k) (b k) w := by
    have h := scale_identity (hq w) (he w) (hc w)
    rw [split w, Finset.sum_mul, map_sum] at h
    exact h
  have heq : ((volume L : ℂ) * 8) * Z = 0 := by
    dsimp only [Z]
    rw [← integral_const_mul]
    simp_rw [point]
    rw [integral_finsetSum _ (fun k _ ↦ hi k)]
    exact Finset.sum_eq_zero fun k _ ↦ van k
  have hv : 0 < volume L := Fintype.card_pos
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hv.ne') (by norm_num)) hz heq

end
end SKEFTHawking.ADW.SimplicialSelection
