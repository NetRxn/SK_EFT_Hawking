import Mathlib
import SKEFTHawking.JonesWenzl
import SKEFTHawking.RepUqFusion

/-!
# Where the Jones-Wenzl recurrence stops, at every level

The Wenzl recurrence for `f^(0), ..., f^(M)` in `TL_n(δ)` needs coefficients with
`c(0) δ = 1` and `c(i+1) (δ - c(i)) = 1` for `i + 1 < M` (`IsWenzlCoeff δ c M`). For
`δ = q + q⁻¹` this file solves the condition completely.

* `isWenzlCoeff_iff_qInt`: over any commutative ring the condition holds exactly when
  `[2], ..., [M+1]` are invertible and `c(i) [i+2] = [i+1]`.
* `exists_isWenzlCoeff_iff`: if `q²` is a primitive `ℓ`-th root of unity in a field and `ℓ ≥ 2`,
  a solution exists exactly for `M ≤ ℓ - 2`.
* `isWenzlCoeff_last`: at `M = ℓ - 2 ≥ 1` the last coefficient is `c(ℓ-3) = δ`, so the next
  condition `c(ℓ-2) (δ - c(ℓ-3)) = 1` reads `0 = 1`.
* `exists_isWenzlCoeff_levelQ_iff`: at `q = exp(iπ/(k+2))`, where `ℓ = k + 2`, a solution exists
  exactly for `M ≤ k`.

The statements concern the recurrence. They do not say that no other element has the property
`e_i g = 0`: section 5 gives an example at `δ = 0`, where the recurrence fails at the first step.

The generators are numbered from 0, and `f^(m)` involves `e_0, ..., e_{m-1}`, that is `m + 1`
strands. These are classical results (Jones 1983, Wenzl 1987).
-/

noncomputable section

namespace SKEFTHawking.JonesWenzlLevels

open SKEFTHawking.RepUqFusion

universe u

/-! ## 1. Values of the q-integers -/

section Ring

variable {k : Type u} [CommRing k]

/-- `[0]_q = 0`. -/
theorem qIntAt_zero (q : kˣ) : qIntAt q 0 = 0 := by rw [qIntAt, qInt_zero, map_zero]

/-- `(q - q⁻¹) [m]_q = q^m - q^(-m)`. -/
theorem sub_inv_mul_qIntAt (q : kˣ) (m : ℕ) :
    ((q : k) - (↑q⁻¹ : k)) * qIntAt q m = (q : k) ^ m - (↑q⁻¹ : k) ^ m := by
  have hq : (q : k) * (↑q⁻¹ : k) = 1 := q.mul_inv
  induction m using Nat.twoStepInduction with
  | zero => rw [qIntAt_zero, mul_zero, pow_zero, pow_zero, sub_self]
  | one => rw [qIntAt_one, mul_one, pow_one, pow_one]
  | more m h0 h1 =>
    have h := qIntAt_add_two q m
    linear_combination ((q : k) - (↑q⁻¹ : k)) * h + ((q : k) + (↑q⁻¹ : k)) * h1 - h0 +
      ((q : k) ^ m - (↑q⁻¹ : k) ^ m) * hq

/-! ## 2. The solutions of the condition on the coefficients -/

/-- **The Wenzl condition in terms of q-integers**, over any commutative ring: for `δ = q + q⁻¹`,
coefficients satisfy the condition up to `M` exactly when `[2], ..., [M+1]` are invertible and
`c(i) [i+2] = [i+1]` for `i < M`. In particular the coefficients that are used are forced. -/
theorem isWenzlCoeff_iff_qInt (q : kˣ) (c : ℕ → k) (M : ℕ) :
    IsWenzlCoeff ((q : k) + (↑q⁻¹ : k)) c M ↔
      ∀ i < M, IsUnit (qIntAt q (i + 2)) ∧ c i * qIntAt q (i + 2) = qIntAt q (i + 1) := by
  constructor
  · rintro ⟨h0, h1⟩ i
    induction i with
    | zero =>
      intro hi
      have h := h0 hi
      rw [← qIntAt_two] at h
      exact ⟨IsUnit.of_mul_eq_one_right _ h, by rw [zero_add, h, zero_add, qIntAt_one]⟩
    | succ i ih =>
      intro hi
      obtain ⟨hu, he⟩ := ih (by omega)
      have h := h1 i hi
      have h3 := qIntAt_add_two q (i + 1)
      have e : c (i + 1) * qIntAt q (i + 1 + 2) = qIntAt q (i + 1 + 1) := by
        change _ = ((q : k) + (↑q⁻¹ : k)) * qIntAt q (i + 2) at h3
        change _ = qIntAt q (i + 2)
        linear_combination qIntAt q (i + 2) * h + c (i + 1) * h3 + c (i + 1) * he
      refine ⟨?_, e⟩
      have hu' : IsUnit (c (i + 1) * qIntAt q (i + 1 + 2)) := by rw [e]; exact hu
      exact isUnit_of_mul_isUnit_right hu'
  · intro h
    exact isWenzlCoeff_qInt q c M (fun i hi => (h i hi).2) fun i hi => (h i (by omega)).1

end Ring

/-! ## 3. Roots of unity -/

section Field

variable {K : Type u} [Field K]

/-- Over a field the condition up to `M` holds exactly when `[2], ..., [M+1]` are nonzero and
`c(i) = [i+1] / [i+2]` for `i < M`. -/
theorem isWenzlCoeff_iff_div (q : Kˣ) (c : ℕ → K) (M : ℕ) :
    IsWenzlCoeff ((q : K) + (↑q⁻¹ : K)) c M ↔
      ∀ i < M, qIntAt q (i + 2) ≠ 0 ∧ c i = qIntAt q (i + 1) / qIntAt q (i + 2) := by
  rw [isWenzlCoeff_iff_qInt]
  refine forall₂_congr fun i _ => ?_
  rw [isUnit_iff_ne_zero]
  exact and_congr_right fun h => (eq_div_iff h).symm

/-- If `q²` is a primitive `ℓ`-th root of unity with `ℓ ≥ 2`, then `[m]_q = 0` exactly when `ℓ`
divides `m`. For `ℓ = 1`, that is `q = ±1`, this fails: there `[m]_q = ±m`. -/
theorem qIntAt_eq_zero_iff {q : Kˣ} {ℓ : ℕ} (hq : IsPrimitiveRoot ((q : K) ^ 2) ℓ) (hℓ : 2 ≤ ℓ)
    (m : ℕ) : qIntAt q m = 0 ↔ ℓ ∣ m := by
  have hi : (q : K) * (↑q⁻¹ : K) = 1 := q.mul_inv
  have h1 : (q : K) - (↑q⁻¹ : K) ≠ 0 := by
    intro h
    refine hq.ne_one (by omega) ?_
    linear_combination (q : K) * h + hi
  have h2 : (q : K) ^ m ≠ 0 := pow_ne_zero _ q.ne_zero
  have h3 : (q : K) ^ m * (↑q⁻¹ : K) ^ m = 1 := by rw [← mul_pow, hi, one_pow]
  have h4 := sub_inv_mul_qIntAt q m
  rw [← hq.pow_eq_one_iff_dvd, ← pow_mul, mul_comm 2 m, pow_mul]
  constructor
  · intro h
    rw [h, mul_zero] at h4
    linear_combination h3 - (q : K) ^ m * h4
  · intro h
    refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero h2 h1)
    linear_combination (q : K) ^ m * h4 + h - h3

variable {q : Kˣ} {ℓ : ℕ}

/-- **The solutions at a root of unity.** Let `q²` be a primitive `ℓ`-th root of unity, `ℓ ≥ 2`,
and `δ = q + q⁻¹`. Coefficients satisfy the condition up to `M` exactly when `M ≤ ℓ - 2` and
`c(i) = [i+1] / [i+2]` for `i < M`. -/
theorem isWenzlCoeff_root_iff (hq : IsPrimitiveRoot ((q : K) ^ 2) ℓ) (hℓ : 2 ≤ ℓ)
    (c : ℕ → K) (M : ℕ) :
    IsWenzlCoeff ((q : K) + (↑q⁻¹ : K)) c M ↔
      M + 2 ≤ ℓ ∧ ∀ i < M, c i = qIntAt q (i + 1) / qIntAt q (i + 2) := by
  rw [isWenzlCoeff_iff_div]
  constructor
  · intro h
    refine ⟨?_, fun i hi => (h i hi).2⟩
    by_contra hM
    refine (h (ℓ - 2) (by omega)).1 ?_
    rw [Nat.sub_add_cancel hℓ]
    exact (qIntAt_eq_zero_iff hq hℓ ℓ).mpr dvd_rfl
  · rintro ⟨hM, h⟩ i hi
    refine ⟨fun h0 => ?_, h i hi⟩
    have := Nat.le_of_dvd (by omega) ((qIntAt_eq_zero_iff hq hℓ _).mp h0)
    omega

/-- **Where the recurrence stops.** For `q²` a primitive `ℓ`-th root of unity with `ℓ ≥ 2` and
`δ = q + q⁻¹`, coefficients for `f^(1), ..., f^(M)` exist exactly when `M ≤ ℓ - 2`. Instances:
`exists_isWenzlCoeff_levelQ_iff`. -/
theorem exists_isWenzlCoeff_iff (hq : IsPrimitiveRoot ((q : K) ^ 2) ℓ) (hℓ : 2 ≤ ℓ) (M : ℕ) :
    (∃ c, IsWenzlCoeff ((q : K) + (↑q⁻¹ : K)) c M) ↔ M + 2 ≤ ℓ := by
  simp only [isWenzlCoeff_root_iff hq hℓ]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, fun _ _ => rfl⟩⟩

/-- **Why it stops.** At the last step `M + 1 = ℓ - 2` the last coefficient is `c(M) = δ`. The
condition for one more step would be `c(M+1) (δ - c(M)) = 1`, that is `0 = 1`. For `ℓ = 2` there is
no coefficient at all, because `δ = 0` (`delta_eq_zero`). Instance: `q = levelQ k` with
`k = M + 1`, see `exists_isWenzlCoeff_levelQ_iff`. -/
theorem isWenzlCoeff_last {M : ℕ} (hq : IsPrimitiveRoot ((q : K) ^ 2) (M + 3)) {c : ℕ → K}
    (hc : IsWenzlCoeff ((q : K) + (↑q⁻¹ : K)) c (M + 1)) : c M = (q : K) + (↑q⁻¹ : K) := by
  obtain ⟨h1, h2⟩ := (isWenzlCoeff_iff_div q c _).mp hc M (by omega)
  have h3 : qIntAt q (M + 1 + 2) = 0 := (qIntAt_eq_zero_iff hq (by omega) _).mpr dvd_rfl
  have h4 := qIntAt_add_two q (M + 1)
  rw [h3, zero_add] at h4
  rw [h2, div_eq_iff h1, h4]

/-- For `ℓ = 2` the parameter is `δ = q + q⁻¹ = 0`, so the first step already fails. -/
theorem delta_eq_zero (hq : IsPrimitiveRoot ((q : K) ^ 2) 2) : (q : K) + (↑q⁻¹ : K) = 0 := by
  rw [← qIntAt_two]
  exact (qIntAt_eq_zero_iff hq le_rfl 2).mpr dvd_rfl

/-- **The next generator kills the last idempotent from both sides together**:
`e_{M+1} f^(M+1) e_{M+1} = 0` for `M + 1 = ℓ - 2`. By `jonesWenzl_idempotent` and
`jonesWenzl_ne_zero` the element `f^(M+1)` itself is a nonzero idempotent. Instance: `q = levelQ k`
with `k = M + 1`, see `exists_isWenzlCoeff_levelQ_iff`. -/
theorem tlE_mul_jonesWenzl_last {n M : ℕ}
    (hq : IsPrimitiveRoot ((q : K) ^ 2) (M + 3)) {c : ℕ → K}
    (hc : IsWenzlCoeff ((q : K) + (↑q⁻¹ : K)) c (M + 1)) (hn : M + 1 < n) :
    tlE K n ((q : K) + (↑q⁻¹ : K)) ⟨M + 1, hn⟩ * jonesWenzl K n _ c (M + 1) hn.le *
      tlE K n _ ⟨M + 1, hn⟩ = 0 := by
  rw [tlE_mul_jonesWenzl_mul_tlE c M hn (hc.mono (by omega)), isWenzlCoeff_last hq hc, sub_self,
    zero_smul]

end Field

/-! ## 4. Level k -/

/-- At level `k` the parameter is `δ = 2 cos(π/(k+2))`. -/
theorem levelQ_delta (k : ℕ) :
    (levelQ k : ℂ) + (↑(levelQ k)⁻¹ : ℂ) = ((2 * Real.cos (Real.pi / (k + 2)) : ℝ) : ℂ) := by
  rw [Units.val_inv_eq_inv_val, levelQ, Units.val_mk0, ← Complex.exp_neg]
  push_cast
  rw [Complex.two_cos]
  congr 2 <;> ring

/-- **Level k.** At `q = exp(iπ/(k+2))`, coefficients for `f^(1), ..., f^(M)` exist exactly when
`M ≤ k`. So the recurrence gives `f^(0), ..., f^(k)` and stops there. -/
theorem exists_isWenzlCoeff_levelQ_iff (k M : ℕ) :
    (∃ c, IsWenzlCoeff ((levelQ k : ℂ) + (↑(levelQ k)⁻¹ : ℂ)) c M) ↔ M ≤ k := by
  rw [exists_isWenzlCoeff_iff (levelQ_isPrimitiveRoot k) (by omega)]
  omega

/-- The elements `f^(0), ..., f^(k)` at level `k`: with `c(i) = [i+1] / [i+2]` and `M ≤ k` the
element `f^(M)` of `TL_n(δ)` is a nonzero idempotent annihilated by `e_0, ..., e_{M-1}`. -/
theorem jonesWenzl_levelQ {k n M : ℕ} (hk : M ≤ k) (hn : M ≤ n) :
    let δ : ℂ := (levelQ k : ℂ) + (↑(levelQ k)⁻¹ : ℂ)
    let f := jonesWenzl ℂ n δ
      (fun i => qIntAt (levelQ k) (i + 1) / qIntAt (levelQ k) (i + 2)) M hn
    f * f = f ∧ f ≠ 0 ∧
      ∀ i : Fin n, (i : ℕ) < M → tlE ℂ n δ i * f = 0 ∧ f * tlE ℂ n δ i = 0 := by
  have hc := (isWenzlCoeff_root_iff (levelQ_isPrimitiveRoot k) (by omega)
    (fun i => qIntAt (levelQ k) (i + 1) / qIntAt (levelQ k) (i + 2)) M).mpr
    ⟨by omega, fun _ _ => rfl⟩
  exact ⟨jonesWenzl_idempotent _ _ _ hc, jonesWenzl_ne_zero _ _ _,
    fun i hi => ⟨tlE_mul_jonesWenzl _ _ _ hc i hi, jonesWenzl_mul_tlE _ _ _ hc i hi⟩⟩

/-- At level 2, `q = exp(iπ/4)`, the parameter satisfies `δ² = 2`. This is the hypothesis of
`isWenzlCoeff_levelTwo_iff` and `not_isWenzlCoeff_levelTwo`. -/
theorem levelQ_two_delta_sq :
    ((levelQ 2 : ℂ) + (↑(levelQ 2)⁻¹ : ℂ)) * ((levelQ 2 : ℂ) + (↑(levelQ 2)⁻¹ : ℂ)) = 2 := by
  have h4 : (levelQ 2 : ℂ) ^ 4 = -1 := by
    simpa using congrArg Units.val (levelQ_pow 2)
  have hi : (levelQ 2 : ℂ) * (↑(levelQ 2)⁻¹ : ℂ) = 1 := (levelQ 2).mul_inv
  generalize (↑(levelQ 2)⁻¹ : ℂ) = p at *
  generalize (levelQ 2 : ℂ) = q at *
  linear_combination p ^ 2 * h4 + (2 - q ^ 2 * (q * p + 1)) * hi

/-- At level 3, `q = exp(iπ/5)`, the parameter satisfies `δ² = δ + 1`. This is the hypothesis of
`isWenzlCoeff_levelThree_iff` and `not_isWenzlCoeff_levelThree`. -/
theorem levelQ_three_delta_sq :
    ((levelQ 3 : ℂ) + (↑(levelQ 3)⁻¹ : ℂ)) * ((levelQ 3 : ℂ) + (↑(levelQ 3)⁻¹ : ℂ)) =
      (levelQ 3 : ℂ) + (↑(levelQ 3)⁻¹ : ℂ) + 1 := by
  have h5 : (levelQ 3 : ℂ) ^ 5 = -1 := by
    simpa using congrArg Units.val (levelQ_pow 3)
  have hi : (levelQ 3 : ℂ) * (↑(levelQ 3)⁻¹ : ℂ) = 1 := (levelQ 3).mul_inv
  have hne : (levelQ 3 : ℂ) + 1 ≠ 0 := by
    intro h
    refine (levelQ_isPrimitiveRoot 3).ne_one (by omega) ?_
    linear_combination ((levelQ 3 : ℂ) - 1) * h
  generalize (↑(levelQ 3)⁻¹ : ℂ) = p at *
  generalize (levelQ 3 : ℂ) = q at *
  have h : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hne
    linear_combination h5
  linear_combination p ^ 2 * h + (2 - (q ^ 2 - q + 1) * (q * p + 1) + p) * hi

/-! ## 5. Annihilation without the recurrence -/

section Cup

variable {k : Type u} [CommRing k] {n : ℕ} {δ : k}

/-- The row of `e_i` in the one-cup module with one more basis vector. -/
private def capRow (δ : k) (i : Fin n) (j : Fin (n + 1)) : k :=
  if (i : ℕ) = j then δ else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0

private def cupMat (δ : k) (i : Fin n) : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  Matrix.vecMulVec (Pi.single i.castSucc 1) (capRow δ i)

private theorem cupMat_mul (i j : Fin n) :
    cupMat δ i * cupMat δ j =
      capRow δ i j.castSucc • Matrix.vecMulVec (Pi.single i.castSucc 1) (capRow δ j) := by
  rw [cupMat, cupMat, Matrix.vecMulVec_mul_vecMulVec, dotProduct_single, mul_one,
    Matrix.vecMulVec_smul]

/-- The one-cup module of `TL_{n+1}(δ)` restricted to the first `n` generators. -/
private def cupRep (k : Type u) [CommRing k] (n : ℕ) (δ : k) :
    TLAlgebra k n δ →ₐ[k] Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (cupMat δ), by
    intro x y h
    cases h with
    | idempotent i =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, AlgHom.commutes]
      rw [cupMat_mul, ← Algebra.smul_def, capRow, ite_eq_left (by simp)]; rfl
    | jones i j h =>
      have h1 : capRow δ i j.castSucc = 1 := by
        rw [capRow, ite_eq_right (by simp only [Fin.val_castSucc]; omega),
          ite_eq_left (by simp only [Fin.val_castSucc]; omega)]
      have h2 : capRow δ j i.castSucc = 1 := by
        rw [capRow, ite_eq_right (by simp only [Fin.val_castSucc]; omega),
          ite_eq_left (by simp only [Fin.val_castSucc]; omega)]
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      rw [cupMat_mul, h1, one_smul]
      rw [cupMat, Matrix.vecMulVec_mul_vecMulVec, dotProduct_single, mul_one, h2, one_smul]
    | far_commute i j h =>
      have h1 : capRow δ i j.castSucc = 0 := by
        rw [capRow, ite_eq_right (by simp only [Fin.val_castSucc]; omega),
          ite_eq_right (by simp only [Fin.val_castSucc]; omega)]
      have h2 : capRow δ j i.castSucc = 0 := by
        rw [capRow, ite_eq_right (by simp only [Fin.val_castSucc]; omega),
          ite_eq_right (by simp only [Fin.val_castSucc]; omega)]
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      rw [cupMat_mul, cupMat_mul, h1, h2, zero_smul, zero_smul]⟩

private theorem cupRep_tlE (i : Fin n) : cupRep k n δ (tlE k n δ i) = cupMat δ i := by
  unfold cupRep tlE tlMk
  erw [RingQuot.liftAlgHom_mkAlgHom_apply]
  exact FreeAlgebra.lift_ι_apply _ _

/-- The generators of `TL_n(δ)` are nonzero over every nontrivial commutative ring, for every `δ`,
including `δ = 0`. -/
theorem tlE_ne_zero_of_nontrivial [Nontrivial k] (i : Fin n) : tlE k n δ i ≠ 0 := by
  intro h
  have h1 := cupRep_tlE (δ := δ) i
  rw [h, map_zero] at h1
  have h2 := congrFun (congrFun h1 i.castSucc) i.succ
  rw [cupMat, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul, capRow,
    ite_eq_right (by simp), ite_eq_left (by simp), Matrix.zero_apply] at h2
  exact zero_ne_one h2

end Cup

/-- **Annihilation without the recurrence.** In `TL_2(0)`, the algebra on two generators with
`δ = 0`, the element `g = 1 - e_0 e_1 - e_1 e_0` is an idempotent different from 0 and 1 and is
annihilated by `e_0` and `e_1` from both sides. The Wenzl condition has no solution there even for
`M = 1`, since it asks for `c(0) · 0 = 1`. So the failure of the recurrence at a step does not
exclude elements with the annihilation property at later steps. -/
theorem annihilated_at_delta_zero (k : Type u) [CommRing k] [Nontrivial k] :
    let g : TLAlgebra k 2 0 := 1 - tlE k 2 0 0 * tlE k 2 0 1 - tlE k 2 0 1 * tlE k 2 0 0
    (∀ i, tlE k 2 0 i * g = 0 ∧ g * tlE k 2 0 i = 0) ∧ g * g = g ∧ g ≠ 0 ∧ g ≠ 1 ∧
      ∀ c : ℕ → k, ¬ IsWenzlCoeff 0 c 1 := by
  intro g
  have sq : ∀ i, tlE k 2 0 i * tlE k 2 0 i = 0 := fun i => by
    rw [tl_idempotent, map_zero, zero_mul]
  have j0 : tlE k 2 0 0 * tlE k 2 0 1 * tlE k 2 0 0 = tlE k 2 0 0 :=
    tl_jones k 2 0 0 1 (by right; norm_num)
  have j1 : tlE k 2 0 1 * tlE k 2 0 0 * tlE k 2 0 1 = tlE k 2 0 1 :=
    tl_jones k 2 0 1 0 (by left; norm_num)
  have ann : ∀ i, tlE k 2 0 i * g = 0 ∧ g * tlE k 2 0 i = 0 := by
    rw [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [mul_sub, mul_sub, mul_one, ← mul_assoc, ← mul_assoc, sq, j0, zero_mul, sub_zero,
        sub_self]
    · rw [sub_mul, sub_mul, one_mul, j0, mul_assoc, sq, mul_zero, sub_zero, sub_self]
    · rw [mul_sub, mul_sub, mul_one, ← mul_assoc, ← mul_assoc, sq, j1, zero_mul, sub_zero,
        sub_self]
    · rw [sub_mul, sub_mul, one_mul, j1, mul_assoc, sq, mul_zero, sub_zero, sub_self]
  have n1 : g ≠ 1 := fun h => by
    have := (ann 0).1
    rw [h, mul_one] at this
    exact tlE_ne_zero_of_nontrivial 0 this
  refine ⟨ann, ?_, ?_, n1, fun c h => ?_⟩
  · have e : ∀ x, g * x = x - tlE k 2 0 0 * (tlE k 2 0 1 * x) -
        tlE k 2 0 1 * (tlE k 2 0 0 * x) := fun x => by
      change (1 - tlE k 2 0 0 * tlE k 2 0 1 - tlE k 2 0 1 * tlE k 2 0 0) * x = _
      rw [sub_mul, sub_mul, one_mul, mul_assoc, mul_assoc]
    rw [e, (ann 0).1, (ann 1).1, mul_zero, mul_zero, sub_zero, sub_zero]
  · intro h
    have h1 : tlE k 2 0 0 * tlE k 2 0 1 + tlE k 2 0 1 * tlE k 2 0 0 = 1 := by
      rw [eq_comm, ← sub_eq_zero, ← sub_sub]; exact h
    have h2 := congrArg (tlCounit k 2 0) h1
    have h3 := tlCounit_jonesWenzl (n := 2) (δ := (0 : k)) (fun _ => 1) 1 (by omega)
    have h4 : tlCounit k 2 0 (tlE k 2 0 0) = 0 := by
      rw [jonesWenzl_one, map_sub, map_one, map_one, one_mul, sub_eq_self] at h3
      exact h3
    rw [map_add, map_mul, map_mul, h4, zero_mul, mul_zero, add_zero, map_one] at h2
    exact zero_ne_one h2
  · have := h.1 (by omega)
    rw [mul_zero] at this
    exact zero_ne_one this

end SKEFTHawking.JonesWenzlLevels
