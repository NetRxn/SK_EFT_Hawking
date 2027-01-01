import SKEFTHawking.CardyCoefficientBound
import SKEFTHawking.EvenUnimodularTheta

/-!
# An upper bound on the coefficients of rank 24 lattice characters

`A` is the Gram matrix of a positive-definite even unimodular form of rank 24, for example three
copies of `E₈` (`e8Sum 3`), and `χ = Θ_A / η²⁴` is its character (`latticeCharacter`). Write
`χ = q⁻¹ ∑ₙ b(n) qⁿ` with `q = exp (2πiτ)`.

* `characterCoeff`: the coefficients `b(n)`, as natural numbers. They are the counts of vectors of
  norm `2k` combined with the numbers of partitions into parts of 24 colours.
* `hasSum_partition`: `∑ₙ p(n) qⁿ = ∏ₙ (1 - qⁿ⁺¹)⁻¹` for complex `|q| < 1`.
* `hasSum_characterCoeff`: the series converges to `q χ(τ)` at every `τ` in the upper half plane.
* `characterCoeff_zero`, `characterCoeff_one`, `characterCoeff_two`: `b(0) = 1`, `b(1) = N₂ + 24`
  and `b(2) = 196884`, where `N₂` is the number of vectors of norm 2. For three copies of `E₈`,
  `b(1) = 744` (`characterCoeff_e8Sum_three_one`).
* `characterCoeff_succ_le`: `b(n + 1) ≤ (N₂ + 1008) exp (-2π) exp (4π √n)` for `n ≥ 1`. This is
  `CardyCoefficientBound.coefficient_bound` with its inversion hypothesis supplied by
  `latticeCharacter_S`, and its constant evaluated from `χ(i) = N₂ + 1008`. For three copies of `E₈`
  the constant is `1728 exp (-2π)` (`characterCoeff_e8Sum_three_succ_le`).

## Scope

The bound is an upper bound on the growth, and nothing else. A lower bound, an asymptotic formula
and the logarithmic correction with coefficient `-3/2` to the logarithm of `b(n)` are not proved in
this file; see `SKEFTHawking.CharacterAsymptotics`. Nothing is said about a horizon or an entropy.
The results are classical and no novelty is claimed. The method of the bound is standard (Hartman,
Keller and Stoica, arXiv:1405.5137, section 2.4 and appendix A).

Not new in Lean either: Tau Ceti
(`TauCeti/NumberTheory/ModularForms/ThetaSeries/RankTwentyFour.lean` and
`TauCeti/Analysis/Complex/ModularForms/LevelOne/JInputs.lean`) has `N₄ + 24 N₂ = 196560`,
`E₆(i) = 0`, `j(i) = 1728` and the coefficients 744 and 196884 of `j = E₄³/Δ`. Tau Ceti is not a
dependency; this is an independent proof.
-/

namespace SKEFTHawking.LatticeCharacterGrowth

open Matrix Complex UpperHalfPlane ModularForm EvenUnimodularRanks EvenUnimodularTheta Filter
open PowerSeries (coeff)
open scoped Real MatrixGroups Topology PowerSeries

local notation "𝕢" => Function.Periodic.qParam

/-! ## Evaluating power series with natural coefficients -/

section Eval

variable {𝕜 : Type*} [RCLike 𝕜] {x a b : 𝕜}

/-- The product of two convergent power series is the series of the formal product. -/
theorem hasSum_coeff_mul {f g : ℕ⟦X⟧} (hf : HasSum (fun n => ((coeff n f : ℕ) : 𝕜) * x ^ n) a)
    (hg : HasSum (fun n => ((coeff n g : ℕ) : 𝕜) * x ^ n) b) :
    HasSum (fun n => ((coeff n (f * g) : ℕ) : 𝕜) * x ^ n) (a * b) := by
  have hf' := summable_norm_iff.2 hf.summable
  have hg' := summable_norm_iff.2 hg.summable
  have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm hf' hg').of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf' hg', hf.tsum_eq,
    hg.tsum_eq] at h
  refine h.congr_fun fun n => ?_
  rw [PowerSeries.coeff_mul, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add, Nat.cast_mul]
  ring

/-- Evaluation of the constant series `1`. -/
theorem hasSum_coeff_one : HasSum (fun n => ((coeff n (1 : ℕ⟦X⟧) : ℕ) : 𝕜) * x ^ n) 1 := by
  refine (hasSum_ite_eq 0 (1 : 𝕜)).congr_fun fun n => ?_
  rw [PowerSeries.coeff_one]
  by_cases hn : n = 0 <;> simp [hn]

/-- Evaluation of a finite product. -/
theorem hasSum_coeff_prod {f : ℕ → ℕ⟦X⟧} {c : ℕ → 𝕜}
    (h : ∀ i, HasSum (fun n => ((coeff n (f i) : ℕ) : 𝕜) * x ^ n) (c i)) (N : ℕ) :
    HasSum (fun n => ((coeff n (∏ i ∈ Finset.range N, f i) : ℕ) : 𝕜) * x ^ n)
      (∏ i ∈ Finset.range N, c i) := by
  induction N with
  | zero => exact hasSum_coeff_one
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact hasSum_coeff_mul ih (h N)

/-- Evaluation of a power. -/
theorem hasSum_coeff_pow {f : ℕ⟦X⟧} (hf : HasSum (fun n => ((coeff n f : ℕ) : 𝕜) * x ^ n) a)
    (k : ℕ) : HasSum (fun n => ((coeff n (f ^ k) : ℕ) : 𝕜) * x ^ n) (a ^ k) := by
  simpa using hasSum_coeff_prod (fun _ => hf) k

/-- The series `∑ₖ X ^ ((i + 1) k)`, which counts partitions into parts of size `i + 1`. -/
def geomSeries (i : ℕ) : ℕ⟦X⟧ := PowerSeries.mk fun n => if (i + 1) ∣ n then 1 else 0

/-- Evaluation of `geomSeries`. -/
theorem hasSum_geomSeries (hx : ‖x‖ < 1) (i : ℕ) :
    HasSum (fun n => ((coeff n (geomSeries i) : ℕ) : 𝕜) * x ^ n) (1 - x ^ (i + 1))⁻¹ := by
  have hxi : ‖x ^ (i + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx i.succ_ne_zero
  refine ((mul_right_injective₀ i.succ_ne_zero).hasSum_iff fun n hn => ?_).1
    ((hasSum_geometric_of_norm_lt_one hxi).congr_fun fun k => ?_)
  · have : ¬ (i + 1) ∣ n := fun ⟨k, hk⟩ => hn ⟨k, hk.symm⟩
    simp [geomSeries, this]
  · simp [geomSeries, pow_mul]

end Eval

/-! ## The generating function of partitions -/

/-- The generating function of the partition numbers. -/
def partitionSeries : ℕ⟦X⟧ := PowerSeries.mk fun n => Fintype.card n.Partition

/-- The coefficients of the partial products of `geomSeries` converge to the partition numbers. -/
theorem tendsto_coeff_prod_geomSeries (n : ℕ) :
    Tendsto (fun N => ((coeff n (∏ i ∈ Finset.range N, geomSeries i) : ℕ) : ℝ)) atTop
      (𝓝 (coeff n partitionSeries : ℕ)) := by
  open PowerSeries.WithPiTopology in
  have h := (Nat.Partition.hasProd_powerSeriesMk_card_restricted ℝ fun _ => True).tendsto_prod_nat
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h
  have hg : ∀ i : ℕ, (∑' j : ℕ, PowerSeries.X ^ ((i + 1) * j) : ℝ⟦X⟧) =
      PowerSeries.map (Nat.castRingHom ℝ) (geomSeries i) := by
    intro i
    have h1 : (∑' j : ℕ, PowerSeries.X ^ ((i + 1) * j) : ℝ⟦X⟧) *
        (1 - PowerSeries.X ^ (i + 1)) = 1 := by
      simp_rw [pow_mul]
      exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
    have h2 : PowerSeries.map (Nat.castRingHom ℝ) (geomSeries i) *
        (1 - PowerSeries.X ^ (i + 1)) = 1 := by
      ext m
      rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one]
      simp only [PowerSeries.coeff_map, geomSeries, PowerSeries.coeff_mk]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · by_cases hle : i + 1 ≤ m
        · have : (i + 1) ∣ m - (i + 1) ↔ (i + 1) ∣ m :=
            (Nat.dvd_add_right (dvd_refl (i + 1))).symm.trans (by rw [Nat.add_sub_cancel' hle])
          simp [hle, this, hm.ne']
        · have : ¬ (i + 1) ∣ m := fun hd => hle (Nat.le_of_dvd hm hd)
          simp [hle, this, hm.ne']
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h2) (h1.trans h2.symm)
  simp only [ite_true, hg, ← map_prod] at h
  have e : ((coeff n partitionSeries : ℕ) : ℝ) = coeff n (PowerSeries.mk fun n =>
      ((Nat.Partition.restricted n fun _ => True).card : ℝ)) := by
    simp [partitionSeries, Nat.Partition.restricted]
  rw [e]
  refine (h n).congr fun N => ?_
  rw [PowerSeries.coeff_map]
  rfl

/-- The coefficients of the partial products of `geomSeries` increase. -/
theorem monotone_coeff_prod_geomSeries (n : ℕ) :
    Monotone fun N => coeff n (∏ i ∈ Finset.range N, geomSeries i) := by
  refine monotone_nat_of_le_succ fun N => ?_
  rw [Finset.prod_range_succ, PowerSeries.coeff_mul]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (show (n, 0) ∈ Finset.HasAntidiagonal.antidiagonal n by simp))
  simp [geomSeries]

/-- **Euler's product for the partition numbers:** `∑ₙ p(n) qⁿ = ∏ₙ (1 - qⁿ⁺¹)⁻¹` for complex
`|q| < 1`. -/
theorem hasSum_partition {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n => (Fintype.card n.Partition : ℂ) * q ^ n)
      (∏' n : ℕ, (1 - q ^ (n + 1)))⁻¹ := by
  let p : ℕ → ℕ := fun n => coeff n partitionSeries
  have hp : ∀ n : ℕ, Fintype.card n.Partition = p n := fun n => by simp [p, partitionSeries]
  simp only [hp]
  let P : ℕ → ℕ → ℕ := fun N n => coeff n (∏ i ∈ Finset.range N, geomSeries i)
  have hle : ∀ N n, (P N n : ℝ) ≤ p n := fun N n =>
    (Nat.mono_cast.comp (monotone_coeff_prod_geomSeries n)).ge_of_tendsto
      (tendsto_coeff_prod_geomSeries n) N
  -- convergence at the real point `r = |q|`
  set r := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg q
  have hr : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hr0]
  have hne : ∀ {z : ℂ}, ‖z‖ < 1 → ∏' n : ℕ, (1 - z ^ (n + 1)) ≠ 0 := fun {z} hz => by
    simp only [sub_eq_add_neg]
    refine tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -z ^ (n + 1)) (fun i h => ?_) ?_
    · have h1 : z ^ (i + 1) = 1 := by linear_combination -h
      have h2 : ‖z‖ ^ (i + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hz i.succ_ne_zero
      rw [← norm_pow, h1, norm_one] at h2
      exact h2.false
    · simpa using (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (norm_nonneg _) hz)
  have hprod : ∀ {z : ℂ}, ‖z‖ < 1 → Tendsto (fun N => ∏ i ∈ Finset.range N, (1 - z ^ (i + 1))⁻¹)
      atTop (𝓝 (∏' n : ℕ, (1 - z ^ (n + 1)))⁻¹) := fun {z} hz => by
    simpa only [Finset.prod_inv_distrib] using
      (multipliable_one_sub_pow hz).hasProd.tendsto_prod_nat.inv₀ (hne hz)
  have hfin : ∀ N, HasSum (fun n => (P N n : ℝ) * r ^ n)
      (∏ i ∈ Finset.range N, (1 - r ^ (i + 1))⁻¹) := fun N =>
    hasSum_coeff_prod (fun i => hasSum_geomSeries (by rwa [Real.norm_of_nonneg hr0]) i) N
  have hlim : Tendsto (fun N => ∏ i ∈ Finset.range N, (1 - r ^ (i + 1))⁻¹) atTop
      (𝓝 ((∏' n : ℕ, (1 - (r : ℂ) ^ (n + 1)))⁻¹).re) := by
    refine ((Complex.continuous_re.tendsto _).comp (hprod hr)).congr fun N => ?_
    simp only [Function.comp_apply]
    exact_mod_cast Complex.ofReal_re (∏ i ∈ Finset.range N, (1 - r ^ (i + 1))⁻¹)
  have hsum : Summable fun n => (p n : ℝ) * r ^ n := by
    refine summable_of_sum_le (c := ((∏' n : ℕ, (1 - (r : ℂ) ^ (n + 1)))⁻¹).re)
      (fun n => by positivity) fun u => ?_
    refine le_of_tendsto_of_tendsto
      (tendsto_finsetSum u fun n _ => (tendsto_coeff_prod_geomSeries n).mul_const (r ^ n)) hlim
      (Eventually.of_forall fun N => ?_)
    exact sum_le_hasSum u (fun n _ => by positivity) (hfin N)
  -- dominated convergence at `q`
  have hbound : ∀ n, ‖(p n : ℂ) * q ^ n‖ = p n * r ^ n :=
    fun n => by rw [norm_mul, norm_pow, Complex.norm_natCast]
  have hdom := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun N n => (P N n : ℂ) * q ^ n)
    (g := fun n => (p n : ℂ) * q ^ n) hsum
    (fun n => by
      have h := (Complex.continuous_ofReal.tendsto _).comp (tendsto_coeff_prod_geomSeries n)
      simpa [Function.comp_def] using h.mul_const (q ^ n))
    (Eventually.of_forall fun N n => by
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (hle N n) (by positivity))
  have hval := tendsto_nhds_unique hdom ((hprod hq).congr fun N =>
    (hasSum_coeff_prod (fun i => hasSum_geomSeries hq i) N).tsum_eq.symm)
  rw [← hval]
  exact (Summable.of_norm (hsum.congr fun n => (hbound n).symm)).hasSum

/-! ## The coefficients of the character -/

variable {A : Matrix (Fin 24) (Fin 24) ℤ}

/-- The series `∑ₙ b(n) qⁿ`: the generating function of the vectors of norm `2n`, times the
generating function of partitions into parts of 24 colours. -/
noncomputable def characterSeries (A : Matrix (Fin 24) (Fin 24) ℤ) : ℕ⟦X⟧ :=
  (PowerSeries.mk fun n => vectorCount A (2 * n)) * partitionSeries ^ 24

/-- The coefficient `b(n)` in `χ = q⁻¹ ∑ₙ b(n) qⁿ`, a natural number. That these are the
coefficients of the character, for a positive-definite even unimodular `A`, is
`hasSum_characterCoeff`. -/
noncomputable def characterCoeff (A : Matrix (Fin 24) (Fin 24) ℤ) (n : ℕ) : ℕ :=
  coeff n (characterSeries A)

/-- **The expansion of the character.** At every `τ` in the upper half plane the series
`∑ₙ b(n) qⁿ` converges to `q χ(τ)`. -/
theorem hasSum_characterCoeff (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (τ : ℍ) :
    HasSum (fun n => (characterCoeff A n : ℂ) * 𝕢 1 τ ^ n) (𝕢 1 τ * latticeCharacter A τ) := by
  have hq : ‖𝕢 1 (τ : ℂ)‖ < 1 := by exact_mod_cast norm_qParam_lt_one 1 τ
  have hΘ : HasSum (fun n => ((coeff n (PowerSeries.mk fun n : ℕ => vectorCount A (2 * n)) : ℕ) :
      ℂ) * 𝕢 1 τ ^ n) (latticeTheta (A.map (Int.cast : ℤ → ℝ)) τ) := by
    simpa using hasSum_vectorCount hA hpd τ
  have hP : HasSum (fun n => ((coeff n partitionSeries : ℕ) : ℂ) * 𝕢 1 τ ^ n)
      (∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (n + 1)))⁻¹ := by
    simpa [partitionSeries] using hasSum_partition hq
  have hη : η (τ : ℂ) ^ 24 = 𝕢 1 τ * (∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (n + 1))) ^ 24 := by
    rw [← (multipliable_one_sub_pow hq).tprod_pow]
    exact discriminant_eq_q_prod τ
  have hq0 : 𝕢 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hval : 𝕢 1 (τ : ℂ) * latticeCharacter A τ = latticeTheta (A.map (Int.cast : ℤ → ℝ)) τ *
      (∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (n + 1)))⁻¹ ^ 24 := by
    unfold latticeCharacter
    rw [hη, inv_pow, mul_div_assoc', mul_div_mul_left _ _ hq0, div_eq_mul_inv]
  rw [hval]
  exact hasSum_coeff_mul hΘ (hasSum_coeff_pow hP 24)

/-- The character at `τ` as `q⁻¹ ∑ₙ b(n) qⁿ`. -/
theorem latticeCharacter_eq_tsum (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) (τ : ℍ) :
    latticeCharacter A τ = (𝕢 1 τ)⁻¹ * ∑' n, (characterCoeff A n : ℂ) * 𝕢 1 τ ^ n := by
  rw [(hasSum_characterCoeff hA hpd τ).tsum_eq,
    inv_mul_cancel_left₀ (Function.Periodic.qParam_ne_zero _)]

/-! ## The first coefficients -/

/-- The number `2` has two partitions, `2` and `1 + 1`. -/
theorem card_partition_two : Fintype.card (Nat.Partition 2) = 2 := by
  have key : ∀ p : Nat.Partition 2, p.parts = {2} ∨ p.parts = {1, 1} := by
    intro p
    have hs := p.parts_sum
    by_cases h : 2 ∈ p.parts
    · obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h
      rw [ht, Multiset.sum_cons] at hs
      have h0 : t = 0 := Multiset.eq_zero_of_forall_notMem fun i hi => by
        have h1 := p.parts_pos (show i ∈ p.parts from ht ▸ Multiset.mem_cons_of_mem hi)
        have h2 := Multiset.le_sum_of_mem hi
        omega
      left
      rw [ht, h0]
      rfl
    · have h1 : ∀ i ∈ p.parts, i = 1 := fun i hi => by
        have h2 := p.parts_pos hi
        have h3 := Multiset.le_sum_of_mem hi
        have h4 : i ≠ 2 := fun h5 => h (h5 ▸ hi)
        omega
      have h2 := Multiset.eq_replicate_card.2 h1
      rw [h2, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
      right
      rw [h2, hs]
      rfl
  rw [← Finset.card_univ, Finset.card_eq_two]
  refine ⟨⟨{2}, by simp, by simp⟩, ⟨{1, 1}, by simp, by simp⟩, fun h => ?_, ?_⟩
  · have h1 := congrArg (fun p : Nat.Partition 2 => p.parts.card) h
    simp at h1
  · ext p
    simpa [Nat.Partition.ext_iff] using key p

/-- The first coefficients of a power of the partition series. -/
theorem coeff_partitionSeries_pow (k : ℕ) :
    coeff 0 (partitionSeries ^ k) = 1 ∧ coeff 1 (partitionSeries ^ k) = k ∧
      2 * coeff 2 (partitionSeries ^ k) = k * (k + 3) := by
  have h0 : coeff 0 partitionSeries = 1 := by
    rw [partitionSeries, PowerSeries.coeff_mk]; decide
  have h1 : coeff 1 partitionSeries = 1 := by
    rw [partitionSeries, PowerSeries.coeff_mk]; decide
  have h2 : coeff 2 partitionSeries = 2 := by
    rw [partitionSeries, PowerSeries.coeff_mk, card_partition_two]
  induction k with
  | zero => simp [PowerSeries.coeff_one]
  | succ k ih =>
    obtain ⟨i0, i1, i2⟩ := ih
    rw [pow_succ]
    generalize partitionSeries ^ k = S at *
    simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self, Nat.sub_zero, zero_add, h0, h1,
      h2, i0, i1, mul_one, one_mul, Nat.reduceSub]
    exact ⟨trivial, by ring, by linarith⟩

/-- `b(0) = 1`. -/
theorem characterCoeff_zero (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) : characterCoeff A 0 = 1 := by
  have h := (coeff_partitionSeries_pow 24).1
  rw [characterCoeff, characterSeries, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, h, PowerSeries.coeff_mk]
  simpa using vectorCount_zero hpd

/-- `b(1) = N₂ + 24`, where `N₂` is the number of vectors of norm 2. -/
theorem characterCoeff_one (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) :
    characterCoeff A 1 = vectorCount A 2 + 24 := by
  obtain ⟨h0, h1, -⟩ := coeff_partitionSeries_pow 24
  have hv : vectorCount A 0 = 1 := vectorCount_zero hpd
  rw [characterCoeff, characterSeries, PowerSeries.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, h1, hv, -PowerSeries.coeff_zero_eq_constantCoeff, h0]
  ring

/-- The number of vectors of norm 4 in rank 24: `N₄ + 24 N₂ = 196560`. -/
theorem vectorCount_four (hA : IsEvenUnimodular A) (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) :
    vectorCount A 4 + 24 * vectorCount A 2 = 196560 := by
  have key : thetaForm A hA hpd 12 (by norm_num) =
      E₄cube + ((vectorCount A 2 : ℂ) - 720) • (CuspForm.discriminant : ModularForm 𝒮ℒ 12) := by
    refine DFunLike.ext _ _ fun τ => ?_
    rw [thetaForm_apply, theta_rank_twentyfour hA hpd, ← E₄cube_apply]
    rfl
  have h4 : (qExpansion 1 E₄).coeff 2 = 2160 := by
    rw [EisensteinSeries.E_qExpansion_coeff _ ⟨2, rfl⟩,
      show bernoulli 4 = -1 / 30 by decide +kernel,
      show ArithmeticFunction.sigma (4 - 1) 2 = 9 by decide +kernel]
    norm_num
  have hE : (qExpansion 1 E₄cube).coeff 2 = 179280 := by
    rw [qExpansion_E₄cube]
    norm_num [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, E₄_coeff_zero, h4,
      E₄_qExpansion_coeff_one, -PowerSeries.coeff_zero_eq_constantCoeff]
  have hΔ : (qExpansion 1 (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).coeff 2 = -24 :=
    discriminant_coeff_two
  have h := thetaForm_qExpansion_coeff hA hpd (w := 12) (by norm_num) 2
  rw [key, FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, map_add,
    PowerSeries.coeff_smul, hE, hΔ] at h
  norm_num at h
  have h' : (vectorCount A 4 : ℂ) + 24 * vectorCount A 2 = 196560 := by linear_combination -h
  exact_mod_cast h'

/-- `b(2) = 196884`, for every positive-definite even unimodular form of rank 24. -/
theorem characterCoeff_two (hA : IsEvenUnimodular A) (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) :
    characterCoeff A 2 = 196884 := by
  obtain ⟨h0, h1, h2⟩ := coeff_partitionSeries_pow 24
  have hv : vectorCount A 0 = 1 := vectorCount_zero hpd
  have h4 := vectorCount_four hA hpd
  rw [characterCoeff, characterSeries, PowerSeries.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, h1, hv, -PowerSeries.coeff_zero_eq_constantCoeff, h0]
  omega

/-- **The constant term of the character of three copies of `E₈` is `b(1) = 744`.** -/
theorem characterCoeff_e8Sum_three_one : characterCoeff (e8Sum 3) 1 = 744 := by
  have h := characterCoeff_one (A := e8Sum 3) (e8Sum_posDef 3)
  rwa [vectorCount_two_e8Sum_three] at h

/-! ## The bound -/

/-- `E₆` vanishes at `i`. -/
theorem E₆_I : E₆ UpperHalfPlane.I = 0 := by
  have h : ((E₆ : ℍ → ℂ) ∣[(6 : ℤ)] ModularGroup.S) UpperHalfPlane.I = E₆ UpperHalfPlane.I :=
    congrFun (E₆.slash_action_eq' _ ⟨ModularGroup.S, rfl⟩) UpperHalfPlane.I
  have hI : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [UpperHalfPlane.modular_S_smul]
    ext
    simp
  have h6 : (Complex.I : ℂ) ^ (-6 : ℤ) = -1 := by
    rw [_root_.zpow_neg, show (6 : ℤ) = ((2 * 3 : ℕ) : ℤ) from rfl, zpow_natCast, pow_mul,
      Complex.I_sq]
    norm_num
  rw [SL_slash_apply, ModularGroup.denom_S, hI, UpperHalfPlane.coe_I, h6] at h
  linear_combination (-1 / 2 : ℂ) * h

/-- **The value of the character at `i`** is `N₂ + 1008`. -/
theorem latticeCharacter_I (hA : IsEvenUnimodular A) (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) :
    latticeCharacter A Complex.I = vectorCount A 2 + 1008 := by
  have hΔ := discriminant_ne_zero UpperHalfPlane.I
  have h1 := discriminant_eq_E₄_cube_sub_E₆_sq UpperHalfPlane.I
  have h2 := theta_rank_twentyfour hA hpd UpperHalfPlane.I
  rw [E₆_I] at h1
  have h3 : latticeCharacter A Complex.I =
      latticeTheta (A.map (Int.cast : ℤ → ℝ)) UpperHalfPlane.I /
        discriminant UpperHalfPlane.I := rfl
  rw [h3, h2, div_eq_iff hΔ]
  linear_combination (-1728 : ℂ) * h1

/-- On the imaginary axis the real series of `CardyCoefficientBound` converges to the character. -/
theorem hasSum_imaginary_axis (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ => (characterCoeff A k : ℝ) * Real.exp (-2 * π * t * k)) ∧
      ((CardyCoefficientBound.shifted (fun k => characterCoeff A k) t : ℝ) : ℂ) =
        latticeCharacter A (Complex.I * t) := by
  let τ : ℍ := ⟨Complex.I * t, by simpa using ht⟩
  have hq : 𝕢 1 (τ : ℂ) = (Real.exp (-2 * π * t) : ℝ) := by
    change cexp (2 * π * Complex.I * (Complex.I * t) / (1 : ℝ)) = _
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (2 * π * t : ℂ) * Complex.I_mul_I
  have h := hasSum_characterCoeff hA hpd τ
  have hterm : ∀ k : ℕ, (characterCoeff A k : ℂ) * 𝕢 1 (τ : ℂ) ^ k =
      (((characterCoeff A k : ℝ) * Real.exp (-2 * π * t * k) : ℝ) : ℂ) := fun k => by
    rw [hq, mul_comm (-2 * π * t) (k : ℝ), Real.exp_natCast_mul]
    push_cast
    rfl
  simp only [hterm] at h
  refine ⟨Complex.summable_ofReal.1 h.summable, ?_⟩
  have h2 : ((CardyCoefficientBound.series (fun k => characterCoeff A k) t : ℝ) : ℂ) =
      𝕢 1 τ * latticeCharacter A τ := by
    rw [CardyCoefficientBound.series, Complex.ofReal_tsum]
    exact h.tsum_eq
  rw [CardyCoefficientBound.shifted, Complex.ofReal_mul, h2, hq, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add]
  simp only [neg_mul, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  rfl

/-- **An upper bound on the growth of the coefficients.** For every positive-definite even
unimodular form of rank 24 with `N₂` vectors of norm 2, and `n ≥ 1`,
`b(n + 1) ≤ (N₂ + 1008) exp (-2π) exp (4π √n)`. -/
theorem characterCoeff_succ_le (hA : IsEvenUnimodular A)
    (hpd : (A.map (Int.cast : ℤ → ℝ)).PosDef) {n : ℕ} (hn : 1 ≤ n) :
    (characterCoeff A (n + 1) : ℝ) ≤
      (vectorCount A 2 + 1008) * Real.exp (-2 * π) * Real.exp (4 * π * √n) := by
  have hinv : ∀ t : ℝ, 0 < t →
      CardyCoefficientBound.shifted (fun k => characterCoeff A k) t =
        CardyCoefficientBound.shifted (fun k => characterCoeff A k) (1 / t) := fun t ht => by
    have h1 := (hasSum_imaginary_axis hA hpd ht).2
    have h2 := (hasSum_imaginary_axis hA hpd (one_div_pos.2 ht)).2
    have hS := latticeCharacter_S A hA.1 hA.2.1 hpd hA.2.2 (Complex.I * t) (by simpa using ht)
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have harg : -1 / (Complex.I * t) = Complex.I * ((1 / t : ℝ) : ℂ) := by
      push_cast
      field_simp
      exact Complex.I_sq.symm
    rw [harg, ← h1, ← h2] at hS
    exact_mod_cast hS.symm
  have hb := CardyCoefficientBound.coefficient_bound (b := fun k => (characterCoeff A k : ℝ))
    (fun k => Nat.cast_nonneg _) (fun t ht => (hasSum_imaginary_axis hA hpd ht).1) hinv n hn
  have hC : CardyCoefficientBound.series (fun k => (characterCoeff A k : ℝ)) 1 =
      (vectorCount A 2 + 1008) * Real.exp (-2 * π) := by
    have h1 := (hasSum_imaginary_axis hA hpd one_pos).2
    rw [Complex.ofReal_one, mul_one, latticeCharacter_I hA hpd] at h1
    have h2 : CardyCoefficientBound.shifted (fun k => (characterCoeff A k : ℝ)) 1 =
        vectorCount A 2 + 1008 := by exact_mod_cast h1
    rw [← h2, CardyCoefficientBound.shifted, mul_right_comm, ← Real.exp_add]
    simp
  rwa [hC] at hb

/-- **Three copies of `E₈`:** `b(n + 1) ≤ 1728 exp (-2π) exp (4π √n)` for `n ≥ 1`. -/
theorem characterCoeff_e8Sum_three_succ_le {n : ℕ} (hn : 1 ≤ n) :
    (characterCoeff (e8Sum 3) (n + 1) : ℝ) ≤
      1728 * Real.exp (-2 * π) * Real.exp (4 * π * √n) := by
  have h := characterCoeff_succ_le (A := e8Sum 3) (e8Sum_evenUnimodular 3) (e8Sum_posDef 3) hn
  rw [vectorCount_two_e8Sum_three] at h
  norm_num at h ⊢
  exact h

end SKEFTHawking.LatticeCharacterGrowth
