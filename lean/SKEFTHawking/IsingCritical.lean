import Mathlib.Combinatorics.SetFamily.FourFunctions
import SKEFTHawking.GriffithsInequality
import SKEFTHawking.IsingPhaseTransition

/-!
# The critical inverse temperature of the Ising model on `ℤᵈ`

The model is the zero-field Ising model of `IsingOrder`, with weight `exp (β s s')` for each bond.
`boxMag β Λ x` is the mean spin at `x` in a finite region `Λ` with plus spins outside.

* `abs_mean_prod_spin_le`: if `|β| ≤ β'`, the mean of a product of spins at `β` with any boundary
  condition is in absolute value at most its mean at `β'` with plus spins outside. This is the
  comparison of couplings of `GriffithsInequality`. So `boxMag` is at least zero and nondecreasing
  in `β ≥ 0` (`boxMag_nonneg`, `boxMag_le_of_le`).
* `mean_mono_boundary`: for `β ≥ 0` the mean of an increasing function increases with the boundary
  condition, by the four functions theorem. So `boxMag` decreases as the region grows
  (`boxMag_anti`).
* `tendsto_boxMag`: the mean spins in the cubes converge, for the full sequence and with the same
  limit `spontMag ι β` at every site. It is the spontaneous magnetisation.
* `existsUnique_iff_spontMag_eq_zero`: for `β ≥ 0` there is exactly one Gibbs measure if and only if
  `spontMag ι β = 0`. So the set of `β ≥ 0` with one Gibbs measure is an interval
  (`existsUnique_of_le`).
* `ising_critical`: for `d ≥ 2` the number `criticalBeta` is larger than `1 / (2 d)` and at most
  `7/10`. Below it there is one Gibbs measure, above it there are Gibbs measures with mean spin `m`
  and `-m` at every site, `m > 0`. It is the supremum of the `β ≥ 0` with one Gibbs measure
  (`criticalBeta_eq_sSup_existsUnique`), and every `β ≥ 0` with `d tanh (2 β) < 1` is below it
  (`lt_criticalBeta`). Neither bound is claimed to be sharp.

Nothing is proved here at `β = criticalBeta` itself, and its value is not computed. The laws in the
cubes are not shown to converge here; see `IsingPlusState.tendsto_plusState` for that.

The results are classical: Griffiths (J. Math. Phys. 8 (1967) 478) and Kelly and Sherman (J. Math.
Phys. 9 (1968) 466) for the monotonicity in `β`; Fortuin, Kasteleyn and Ginibre (Commun. Math. Phys.
22 (1971) 89) and Holley (Commun. Math. Phys. 36 (1974) 227) for the order of the boundary
conditions; Lebowitz and Martin-Löf (Commun. Math. Phys. 25 (1972) 276) for the criterion of
uniqueness. No novelty is claimed.
-/

namespace SKEFTHawking.IsingCritical

open Finset MeasureTheory IsingContour IsingOrder
open ClassicalIsing (spin)
open Griffiths (spinProd energy)
open MarkovSemigroups (IsGibbsMeasure)
open scoped symmDiff Topology BoundedContinuousFunction

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Means in a finite region -/

private theorem mean_le_of_le (β : ℝ) (Λ : Finset (ι → ℤ)) {f : Config ι → ℝ} {c : ℝ}
    (h : ∀ τ, f τ ≤ c) (η : Config ι) : mean β Λ f η ≤ c := by
  rw [mean, div_le_iff₀ (partition_pos β Λ η), partition, mul_sum]
  refine sum_le_sum fun ξ _ => ?_
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (h _) (weight_pos _ _ _).le

private theorem mean_add (β : ℝ) (Λ : Finset (ι → ℤ)) (f g : Config ι → ℝ) (η : Config ι) :
    mean β Λ (fun τ => f τ + g τ) η = mean β Λ f η + mean β Λ g η := by
  unfold mean
  rw [← add_div, ← sum_add_distrib]
  simp only [mul_add]

private theorem mean_sub (β : ℝ) (Λ : Finset (ι → ℤ)) (f g : Config ι → ℝ) (η : Config ι) :
    mean β Λ (fun τ => f τ - g τ) η = mean β Λ f η - mean β Λ g η := by
  unfold mean
  rw [← sub_div, ← sum_sub_distrib]
  simp only [mul_sub]

/-! ### Griffiths inequalities in a finite region -/

omit [DecidableEq ι] in
/-- In the glued configuration the spins of `B` outside `Λ` are those of the boundary condition. -/
private theorem prod_spin_glue (Λ B : Finset (ι → ℤ)) (ξ : Λ → Bool) (η : Config ι) :
    ∏ x ∈ B, spin (glue Λ ξ η x) =
      (∏ x ∈ B \ Λ, spin (η x)) * spinProd (B.subtype (· ∈ Λ)) ξ := by
  rw [← prod_inter_mul_prod_sdiff B Λ, mul_comm]
  congr 1
  · exact prod_congr rfl fun x hx => by rw [glue_notMem _ _ (mem_sdiff.1 hx).2]
  · rw [spinProd]
    refine (prod_bij (fun (y : Λ) _ => y.1)
      (fun y hy => mem_inter.2 ⟨mem_subtype.1 hy, y.2⟩) (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, (mem_inter.1 hx).2⟩, mem_subtype.2 (mem_inter.1 hx).1, rfl⟩)
      fun y _ => ?_).symm
    rw [glue_mem _ _ y.2]

/-- The ends of a bond in `Λ`. -/
private def bondSites (Λ : Finset (ι → ℤ)) (b : Bond ι) : Finset Λ :=
  ({b.1} : Finset (ι → ℤ)).subtype (· ∈ Λ) ∆
    ({shift b.1 b.2 1} : Finset (ι → ℤ)).subtype (· ∈ Λ)

/-- The product of the spins at the ends of a bond outside `Λ`. -/
private def bondSign (Λ : Finset (ι → ℤ)) (η : Config ι) (b : Bond ι) : ℝ :=
  (∏ x ∈ {b.1} \ Λ, spin (η x)) * ∏ x ∈ {shift b.1 b.2 1} \ Λ, spin (η x)

private theorem weight_glue (β : ℝ) (Λ : Finset (ι → ℤ)) (ξ : Λ → Bool) (η : Config ι) :
    weight β Λ (glue Λ ξ η) =
      Real.exp (energy (touching Λ) (bondSites Λ) (fun b => β * bondSign Λ η b) ξ) := by
  rw [weight, bondSum, energy, mul_sum]
  refine congrArg _ (sum_congr rfl fun b _ => ?_)
  have h1 := prod_spin_glue Λ {b.1} ξ η
  have h2 := prod_spin_glue Λ {shift b.1 b.2 1} ξ η
  rw [prod_singleton] at h1 h2
  rw [h1, h2, bondSites, ← Griffiths.spinProd_mul, bondSign]
  ring

private theorem mean_prod_spin (β : ℝ) (Λ B : Finset (ι → ℤ)) (η : Config ι) :
    mean β Λ (fun τ => ∏ x ∈ B, spin (τ x)) η = (∏ x ∈ B \ Λ, spin (η x)) *
      Griffiths.expect (touching Λ) (bondSites Λ) (fun b => β * bondSign Λ η b)
        (spinProd (B.subtype (· ∈ Λ))) := by
  unfold mean partition Griffiths.expect
  simp only [weight_glue, prod_spin_glue]
  rw [mul_div_assoc', mul_sum]
  congr 1
  exact sum_congr rfl fun ξ _ => by ring

omit [Fintype ι] [DecidableEq ι] in
private theorem abs_prod_spin (B : Finset (ι → ℤ)) (η : Config ι) :
    |∏ x ∈ B, spin (η x)| = 1 := by
  rw [abs_prod]
  exact prod_eq_one fun x _ => ClassicalIsing.abs_spin _

omit [Fintype ι] [DecidableEq ι] in
private theorem prod_spin_true (B : Finset (ι → ℤ)) : ∏ _x ∈ B, spin true = 1 :=
  prod_eq_one fun _ _ => by simp [spin]

/-- **Comparison with plus boundary spins.** If `|β| ≤ β'`, then for every boundary condition the
mean of a product of spins at `β` is in absolute value at most the mean at `β'` with plus spins
outside. The plus spins act as fields that are at least zero. -/
theorem abs_mean_prod_spin_le {β β' : ℝ} (h : |β| ≤ β') (Λ B : Finset (ι → ℤ)) (η : Config ι) :
    |mean β Λ (fun τ => ∏ x ∈ B, spin (τ x)) η| ≤
      mean β' Λ (fun τ => ∏ x ∈ B, spin (τ x)) fun _ => true := by
  rw [mean_prod_spin, mean_prod_spin, abs_mul, abs_prod_spin, prod_spin_true, one_mul, one_mul]
  refine Griffiths.abs_expect_spinProd_le _ _ (fun b _ => ?_) _
  rw [bondSign, bondSign, abs_mul, abs_mul, abs_prod_spin, abs_prod_spin, prod_spin_true,
    prod_spin_true, mul_one, mul_one, mul_one]
  exact h

/-- The mean spin at `x` in the region `Λ` with plus spins outside. -/
def boxMag (β : ℝ) (Λ : Finset (ι → ℤ)) (x : ι → ℤ) : ℝ :=
  ∫ τ, spin (τ x) ∂((isingSpec ι β).condDist Λ fun _ => true)

private theorem boxMag_eq_mean (β : ℝ) (Λ : Finset (ι → ℤ)) (x : ι → ℤ) :
    boxMag β Λ x = mean β Λ (fun τ => spin (τ x)) fun _ => true :=
  integral_boxLaw β Λ _ _

/-- If `|β| ≤ β'`, the mean spin at `β` for any boundary condition is in absolute value at most the
mean spin at `β'` with plus spins outside. -/
theorem abs_integral_spin_le_boxMag {β β' : ℝ} (h : |β| ≤ β') (Λ : Finset (ι → ℤ)) (x : ι → ℤ)
    (η : Config ι) : |∫ τ, spin (τ x) ∂((isingSpec ι β).condDist Λ η)| ≤ boxMag β' Λ x := by
  have h1 := abs_mean_prod_spin_le h Λ {x} η
  simp only [prod_singleton] at h1
  rw [boxMag_eq_mean, isingSpec_condDist, integral_boxLaw]
  exact h1

/-- For `β ≥ 0` the mean spin with plus spins outside is at least zero. -/
theorem boxMag_nonneg {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset (ι → ℤ)) (x : ι → ℤ) : 0 ≤ boxMag β Λ x :=
  (abs_nonneg _).trans (abs_integral_spin_le_boxMag (abs_of_nonneg hβ).le Λ x fun _ => true)

/-- **Monotonicity in `β`.** With plus spins outside, the mean spin is nondecreasing in `β ≥ 0`. -/
theorem boxMag_le_of_le {β β' : ℝ} (hβ : 0 ≤ β) (h : β ≤ β') (Λ : Finset (ι → ℤ)) (x : ι → ℤ) :
    boxMag β Λ x ≤ boxMag β' Λ x :=
  (le_abs_self _).trans
    (abs_integral_spin_le_boxMag ((abs_of_nonneg hβ).trans_le h) Λ x fun _ => true)

/-! ### Order of the boundary conditions -/

private theorem spin_mono {a b : Bool} (h : a ≤ b) : spin a ≤ spin b := by
  revert h
  cases a <;> cases b <;> norm_num [spin]

private theorem spin_four (p q p' q' : Bool) : spin p * spin q + spin p' * spin q' ≤
    spin (p && p') * spin (q && q') + spin (p || p') * spin (q || q') := by
  cases p <;> cases q <;> cases p' <;> cases q' <;> norm_num [spin]

/-- **Order of the boundary conditions.** For `β ≥ 0` the mean of an increasing function is an
increasing function of the boundary condition, where minus is below plus. -/
theorem mean_mono_boundary {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset (ι → ℤ)) {f : Config ι → ℝ}
    (hf : Monotone f) {η η' : Config ι} (h : η ≤ η') : mean β Λ f η ≤ mean β Λ f η' := by
  have hc (τ : Config ι) : 0 ≤ f τ - f fun _ => false :=
    sub_nonneg.2 (hf fun x => Bool.false_le _)
  have hinf (ξ ζ : Λ → Bool) : glue Λ (ξ ⊓ ζ) η = glue Λ ξ η ⊓ glue Λ ζ η' := funext fun x => by
    by_cases hx : x ∈ Λ
    · rw [Pi.inf_apply, glue_mem _ _ hx, glue_mem _ _ hx, glue_mem _ _ hx, Pi.inf_apply]
    · rw [Pi.inf_apply, glue_notMem _ _ hx, glue_notMem _ _ hx, glue_notMem _ _ hx,
        inf_eq_left.2 (h x)]
  have hsup (ξ ζ : Λ → Bool) : glue Λ (ξ ⊔ ζ) η' = glue Λ ξ η ⊔ glue Λ ζ η' := funext fun x => by
    by_cases hx : x ∈ Λ
    · rw [Pi.sup_apply, glue_mem _ _ hx, glue_mem _ _ hx, glue_mem _ _ hx, Pi.sup_apply]
    · rw [Pi.sup_apply, glue_notMem _ _ hx, glue_notMem _ _ hx, glue_notMem _ _ hx,
        sup_eq_right.2 (h x)]
  have hw (ξ ζ : Λ → Bool) : weight β Λ (glue Λ ξ η) * weight β Λ (glue Λ ζ η') ≤
      weight β Λ (glue Λ (ξ ⊓ ζ) η) * weight β Λ (glue Λ (ξ ⊔ ζ) η') := by
    rw [hinf, hsup]
    simp only [weight]
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hβ
    unfold bondSum
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun b _ => spin_four _ _ _ _
  have hw0 (ξ : Λ → Bool) (ρ : Config ι) : 0 ≤ weight β Λ (glue Λ ξ ρ) := (weight_pos _ _ _).le
  have key := four_functions_theorem_univ
    (fun ξ : Λ → Bool => weight β Λ (glue Λ ξ η) * (f (glue Λ ξ η) - f fun _ => false))
    (fun ξ => weight β Λ (glue Λ ξ η')) (fun ξ => weight β Λ (glue Λ ξ η))
    (fun ξ => weight β Λ (glue Λ ξ η') * (f (glue Λ ξ η') - f fun _ => false))
    (fun ξ => mul_nonneg (hw0 _ _) (hc _)) (fun ξ => hw0 _ _) (fun ξ => hw0 _ _)
    (fun ξ => mul_nonneg (hw0 _ _) (hc _)) fun ξ ζ => by
      have hle : f (glue Λ ξ η) ≤ f (glue Λ (ξ ⊔ ζ) η') := hf (by rw [hsup]; exact le_sup_left)
      have h1 := mul_le_mul (hw ξ ζ) (sub_le_sub_right hle (f fun _ => false)) (hc _)
        (mul_nonneg (hw0 _ _) (hw0 _ _))
      linarith
  have he (ρ : Config ι) :
      ∑ ξ : Λ → Bool, weight β Λ (glue Λ ξ ρ) * (f (glue Λ ξ ρ) - f fun _ => false) =
        ∑ ξ : Λ → Bool, weight β Λ (glue Λ ξ ρ) * f (glue Λ ξ ρ) -
          partition β Λ ρ * f fun _ => false := by
    simp only [mul_sub, sum_sub_distrib, partition, sum_mul]
  rw [he, he] at key
  change _ * partition β Λ η' ≤ partition β Λ η * _ at key
  rw [mean, mean, div_le_div_iff₀ (partition_pos β Λ η) (partition_pos β Λ η')]
  linarith

/-- For `β ≥ 0` and plus spins outside, the mean of an increasing function decreases as the region
grows. -/
theorem mean_plus_anti {β : ℝ} (hβ : 0 ≤ β) {Λ Δ : Finset (ι → ℤ)} (h : Λ ⊆ Δ) {f : Config ι → ℝ}
    (hf : Monotone f) : mean β Δ f (fun _ => true) ≤ mean β Λ f fun _ => true := by
  rw [← mean_mean β h f]
  exact mean_le_of_le β Δ (fun τ => mean_mono_boundary hβ Λ hf fun x => Bool.le_true _) _

/-- **Monotonicity in the region.** For `β ≥ 0` the mean spin with plus spins outside decreases as
the region grows. -/
theorem boxMag_anti {β : ℝ} (hβ : 0 ≤ β) {Λ Δ : Finset (ι → ℤ)} (h : Λ ⊆ Δ) (x : ι → ℤ) :
    boxMag β Δ x ≤ boxMag β Λ x := by
  rw [boxMag_eq_mean, boxMag_eq_mean]
  exact mean_plus_anti hβ h fun σ τ hστ => spin_mono (hστ x)

/-! ### Translations -/

/-- The region `Λ + v`. -/
private def translate (v : ι → ℤ) (Λ : Finset (ι → ℤ)) : Finset (ι → ℤ) :=
  Λ.map (Equiv.addRight v).toEmbedding

omit [Fintype ι] [DecidableEq ι] in
private theorem mem_translate {v : ι → ℤ} {Λ : Finset (ι → ℤ)} {x : ι → ℤ} :
    x ∈ translate v Λ ↔ x - v ∈ Λ := by
  rw [translate, mem_map_equiv, Equiv.addRight_symm, Equiv.coe_addRight, sub_eq_add_neg]

omit [Fintype ι] in
private theorem shift_add (x v : ι → ℤ) (i : ι) (n : ℤ) : shift (x + v) i n = shift x i n + v := by
  simp only [shift]
  abel

private theorem bondSum_translate (v : ι → ℤ) (Λ : Finset (ι → ℤ)) (τ : Config ι) :
    bondSum (translate v Λ) τ = bondSum Λ fun y => τ (y + v) := by
  unfold bondSum
  refine sum_nbij' (fun b => (b.1 - v, b.2)) (fun b => (b.1 + v, b.2)) (fun b hb => ?_)
    (fun b hb => ?_) (fun b _ => by simp) (fun b _ => by simp) fun b _ => ?_
  · rw [mem_touching, mem_translate, mem_translate] at hb
    rw [mem_touching]
    rwa [sub_eq_add_neg, shift_add, ← sub_eq_add_neg, ← sub_eq_add_neg]
  · rw [mem_touching, mem_translate, mem_translate, shift_add, add_sub_cancel_right,
      add_sub_cancel_right]
    exact mem_touching.1 hb
  · simp only [← shift_add, sub_add_cancel]

/-- The mean spin at `x + v` in `Λ + v` is the mean spin at `x` in `Λ`. -/
private theorem boxMag_translate (β : ℝ) (v : ι → ℤ) (Λ : Finset (ι → ℤ)) (x : ι → ℤ) :
    boxMag β (translate v Λ) (x + v) = boxMag β Λ x := by
  let e : Λ ≃ translate v Λ := (Equiv.addRight v).subtypeEquiv fun y => by
    rw [mem_translate, Equiv.coe_addRight, add_sub_cancel_right]
  let E : (translate v Λ → Bool) ≃ (Λ → Bool) := e.symm.arrowCongr (Equiv.refl Bool)
  have hglue (ξ : translate v Λ → Bool) : glue Λ (E ξ) (fun _ => true) =
      fun y => glue (translate v Λ) ξ (fun _ => true) (y + v) := funext fun y => by
    have hiff : y + v ∈ translate v Λ ↔ y ∈ Λ := by rw [mem_translate, add_sub_cancel_right]
    by_cases hy : y ∈ Λ
    · rw [glue_mem _ _ hy, glue_mem _ _ (hiff.2 hy)]
      rfl
    · rw [glue_notMem _ _ hy, glue_notMem _ _ (mt hiff.1 hy)]
  have hsum (F : Config ι → ℝ) : ∑ ξ : translate v Λ → Bool,
      F (fun y => glue (translate v Λ) ξ (fun _ => true) (y + v)) =
        ∑ ξ : Λ → Bool, F (glue Λ ξ fun _ => true) := by
    rw [← Equiv.sum_comp E]
    exact sum_congr rfl fun ξ _ => by rw [hglue]
  have hw (τ : Config ι) : weight β (translate v Λ) τ = weight β Λ fun y => τ (y + v) := by
    rw [weight, weight, bondSum_translate]
  rw [boxMag_eq_mean, boxMag_eq_mean, mean, mean, partition, partition]
  simp only [hw]
  rw [hsum (weight β Λ), ← hsum fun τ => weight β Λ τ * spin (τ x)]

/-! ### The spontaneous magnetisation -/

/-- **The spontaneous magnetisation** at inverse temperature `β ≥ 0`: the infimum over the cubes of
the mean spin at the origin with plus spins outside. By `tendsto_boxMag` it is the limit of the mean
spins at every site. -/
def spontMag (ι : Type*) [Fintype ι] [DecidableEq ι] (β : ℝ) : ℝ := ⨅ n, boxMag β (cube ι n) 0

private theorem bddBelow_boxMag {β : ℝ} (hβ : 0 ≤ β) :
    BddBelow (Set.range fun n => boxMag β (cube ι n) 0) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact boxMag_nonneg hβ _ _⟩

/-- For `β ≥ 0` the spontaneous magnetisation is at least zero. -/
theorem spontMag_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ spontMag ι β :=
  le_ciInf fun _ => boxMag_nonneg hβ _ _

/-- **The spontaneous magnetisation is nondecreasing in `β ≥ 0`.** -/
theorem spontMag_le_of_le {β β' : ℝ} (hβ : 0 ≤ β) (h : β ≤ β') : spontMag ι β ≤ spontMag ι β' :=
  ciInf_mono (bddBelow_boxMag hβ) fun _ => boxMag_le_of_le hβ h _ _

private theorem add_mem_cube {n k : ℕ} {x y : ι → ℤ} (hy : y ∈ cube ι n)
    (hk : ∀ j, (x j).natAbs ≤ k) : y + x ∈ cube ι (n + k) ∧ y - x ∈ cube ι (n + k) := by
  obtain ⟨h1, h2⟩ := mem_Icc.1 hy
  have h (j : ι) : -(n : ℤ) ≤ y j ∧ y j ≤ n := ⟨h1 j, h2 j⟩
  refine ⟨mem_Icc.2 ⟨fun j => ?_, fun j => ?_⟩, mem_Icc.2 ⟨fun j => ?_, fun j => ?_⟩⟩
  · have := h j; have := hk j
    change -((n + k : ℕ) : ℤ) ≤ y j + x j
    omega
  · have := h j; have := hk j
    change y j + x j ≤ ((n + k : ℕ) : ℤ)
    omega
  · have := h j; have := hk j
    change -((n + k : ℕ) : ℤ) ≤ y j - x j
    omega
  · have := h j; have := hk j
    change y j - x j ≤ ((n + k : ℕ) : ℤ)
    omega

private theorem cube_mono {m n : ℕ} (h : m ≤ n) : cube ι m ⊆ cube ι n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  intro y hy
  have h1 := (add_mem_cube (k := k) (x := 0) hy fun j => Nat.zero_le _).1
  rwa [add_zero] at h1

/-- **Convergence of the mean spins.** For `β ≥ 0` and every site `x`, the mean spins at `x` in the
cubes with plus spins outside converge to the spontaneous magnetisation. -/
theorem tendsto_boxMag {β : ℝ} (hβ : 0 ≤ β) (x : ι → ℤ) :
    Filter.Tendsto (fun n => boxMag β (cube ι n) x) Filter.atTop (𝓝 (spontMag ι β)) := by
  have h0 : Filter.Tendsto (fun n => boxMag β (cube ι n) 0) Filter.atTop (𝓝 (spontMag ι β)) :=
    tendsto_atTop_ciInf (fun m n h => boxMag_anti hβ (cube_mono h) 0) (bddBelow_boxMag hβ)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ j, (x j).natAbs ≤ k :=
    ⟨∑ j, (x j).natAbs, fun j =>
      single_le_sum (f := fun j => (x j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)⟩
  have ht (n : ℕ) : boxMag β (translate x (cube ι n)) x = boxMag β (cube ι n) 0 := by
    have := boxMag_translate β x (cube ι n) 0
    rwa [zero_add] at this
  have hlow (n : ℕ) : boxMag β (cube ι (n + k)) 0 ≤ boxMag β (cube ι n) x := by
    rw [← ht]
    exact boxMag_anti hβ (fun y hy => mem_translate.2 (add_mem_cube hy hk).2) x
  have hup (n : ℕ) : boxMag β (cube ι (n + k)) x ≤ boxMag β (cube ι n) 0 := by
    rw [← ht]
    refine boxMag_anti hβ (fun y hy => ?_) x
    have := (add_mem_cube (mem_translate.1 hy) hk).1
    rwa [sub_add_cancel] at this
  refine (Filter.tendsto_add_atTop_iff_nat k).1 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((Filter.tendsto_add_atTop_iff_nat k).2 ((Filter.tendsto_add_atTop_iff_nat k).2 h0)) h0
    (fun n => hlow (n + k)) hup

/-- **Gibbs measures with both signs of the spontaneous magnetisation.** For `β ≥ 0` there are Gibbs
measures with mean spin equal to the spontaneous magnetisation at every site, and with mean spin
equal to its negative at every site. -/
theorem exists_isGibbsMeasure_spontMag {β : ℝ} (hβ : 0 ≤ β) :
    ∃ μ ν : ProbabilityMeasure (Config ι),
      IsGibbsMeasure (isingSpec ι β) (μ : Measure (Config ι)) ∧
      IsGibbsMeasure (isingSpec ι β) (ν : Measure (Config ι)) ∧
      (∀ x, ∫ τ, spin (τ x) ∂(μ : Measure (Config ι)) = spontMag ι β) ∧
      ∀ x, ∫ τ, spin (τ x) ∂(ν : Measure (Config ι)) = -spontMag ι β := by
  obtain ⟨μ, hμ, U, hUle, hU⟩ := exists_isGibbsMeasure_limit (ι := ι) β fun _ => true
  obtain ⟨ν, hν, V, hVle, hV⟩ := exists_isGibbsMeasure_limit (ι := ι) β fun _ => false
  let s : (ι → ℤ) → (Config ι →ᵇ ℝ) := fun x =>
    BoundedContinuousFunction.mkOfCompact ⟨fun τ => spin (τ x), continuous_spin x⟩
  refine ⟨μ, ν, hμ, hν, fun x => ?_, fun x => ?_⟩
  · exact tendsto_nhds_unique (hU (s x)) ((tendsto_boxMag hβ x).mono_left hUle)
  · exact tendsto_nhds_unique (hV (s x)) (((tendsto_boxMag hβ x).neg.mono_left hVle).congr
      fun n => (magnetisation_minus β (cube ι n) x).symm)

/-! ### Uniqueness and the spontaneous magnetisation -/

/-- All spins in `B` are plus. -/
private def allPlus (B : Finset (ι → ℤ)) : Set (Config ι) := {τ | ∀ x ∈ B, τ x = true}

omit [Fintype ι] [DecidableEq ι] in
private theorem measurableSet_allPlus (B : Finset (ι → ℤ)) : MeasurableSet (allPlus B) := by
  have h : allPlus B = ⋂ x ∈ B, {τ : Config ι | τ x = true} := by
    ext τ
    simp [allPlus]
  rw [h]
  exact B.measurableSet_biInter fun x _ => measurableSet_spin_eq x true

omit [Fintype ι] [DecidableEq ι] in
private theorem allPlus_mono {B : Finset (ι → ℤ)} {σ τ : Config ι} (h : σ ≤ τ)
    (hσ : σ ∈ allPlus B) : τ ∈ allPlus B := fun x hx => by
  have h1 := h x
  rw [hσ x hx] at h1
  exact top_le_iff.1 h1

omit [Fintype ι] [DecidableEq ι] in
private theorem monotone_allPlus (B : Finset (ι → ℤ)) :
    Monotone ((allPlus B).indicator (1 : Config ι → ℝ)) := fun σ τ h => by
  by_cases hσ : σ ∈ allPlus B
  · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem (allPlus_mono h hσ)]
    exact le_rfl
  · rw [Set.indicator_of_notMem hσ]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) τ

omit [Fintype ι] [DecidableEq ι] in
/-- If a configuration increases, the sum of the spins in `B` grows at least by twice the growth of
the indicator of `allPlus B`. -/
private theorem monotone_sum_sub (B : Finset (ι → ℤ)) : Monotone fun τ : Config ι =>
    ∑ x ∈ B, spin (τ x) - ((allPlus B).indicator 1 τ + (allPlus B).indicator 1 τ) := by
  intro σ τ h
  have hs (x : ι → ℤ) : spin (σ x) ≤ spin (τ x) := spin_mono (h x)
  have hsum : ∑ x ∈ B, spin (σ x) ≤ ∑ x ∈ B, spin (τ x) := sum_le_sum fun x _ => hs x
  change ∑ x ∈ B, spin (σ x) - _ ≤ ∑ x ∈ B, spin (τ x) - _
  by_cases hσ : σ ∈ allPlus B
  · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem (allPlus_mono h hσ)]
    exact sub_le_sub_right hsum _
  · by_cases hτ : τ ∈ allPlus B
    · obtain ⟨x, hx, hσx⟩ : ∃ x ∈ B, σ x ≠ true := by
        by_contra hc
        push Not at hc
        exact hσ hc
      have h1 := single_le_sum (f := fun x => spin (τ x) - spin (σ x))
        (fun y _ => sub_nonneg.2 (hs y)) hx
      rw [sum_sub_distrib] at h1
      have h2 : spin (τ x) - spin (σ x) = 2 := by
        rw [hτ x hx, Bool.eq_false_of_not_eq_true hσx]
        norm_num [spin]
      rw [Set.indicator_of_notMem hσ, Set.indicator_of_mem hτ, Pi.one_apply]
      linarith
    · rw [Set.indicator_of_notMem hσ, Set.indicator_of_notMem hτ]
      exact sub_le_sub_right hsum _

/-- The probabilities that all spins in `B` are plus, for plus and for minus spins outside, differ
at most by the sum of the mean spins. -/
private theorem mean_allPlus_sub_le {β : ℝ} (hβ : 0 ≤ β) (Λ B : Finset (ι → ℤ)) :
    mean β Λ ((allPlus B).indicator 1) (fun _ => true) -
      mean β Λ ((allPlus B).indicator 1) (fun _ => false) ≤ ∑ x ∈ B, boxMag β Λ x := by
  have h := mean_mono_boundary hβ Λ (monotone_sum_sub B)
    (show (fun _ => false : Config ι) ≤ fun _ => true from fun _ => Bool.false_le _)
  rw [mean_sub, mean_sub, mean_add, mean_add, mean_sum, mean_sum] at h
  have hm : ∑ x ∈ B, mean β Λ (fun τ => spin (τ x)) (fun _ => false) =
      -∑ x ∈ B, boxMag β Λ x := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    have h1 := magnetisation_minus β Λ x
    rw [isingSpec_condDist, integral_boxLaw] at h1
    exact h1
  have hp : ∑ x ∈ B, mean β Λ (fun τ => spin (τ x)) (fun _ => true) = ∑ x ∈ B, boxMag β Λ x :=
    sum_congr rfl fun x _ => (boxMag_eq_mean β Λ x).symm
  rw [hm, hp] at h
  linarith

/-- Every Gibbs measure lies between the finite-volume laws with minus and with plus spins outside,
here for the probability that all spins in `B` are plus. -/
private theorem isGibbsMeasure_allPlus_mem {β : ℝ} (hβ : 0 ≤ β) {μ : Measure (Config ι)}
    [IsProbabilityMeasure μ] (hμ : IsGibbsMeasure (isingSpec ι β) μ) (Λ B : Finset (ι → ℤ)) :
    mean β Λ ((allPlus B).indicator 1) (fun _ => false) ≤ (μ (allPlus B)).toReal ∧
      (μ (allPlus B)).toReal ≤ mean β Λ ((allPlus B).indicator 1) (fun _ => true) := by
  have hA := measurableSet_allPlus B
  have hi : Integrable (fun σ => mean β Λ ((allPlus B).indicator 1) σ) μ := by
    refine Integrable.of_bound
      (measurable_mean β Λ (measurable_one.indicator hA)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun σ => ?_)
    rw [← toReal_boxLaw β Λ σ hA, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have h : (μ (allPlus B)).toReal = ∫ σ, mean β Λ ((allPlus B).indicator 1) σ ∂μ :=
    (hμ.dlr Λ _ hA).trans (integral_congr_ae
      (Filter.Eventually.of_forall fun σ => toReal_boxLaw β Λ σ hA))
  rw [h]
  constructor
  · have h1 := integral_mono (integrable_const _) hi fun σ =>
      mean_mono_boundary hβ Λ (monotone_allPlus B)
        (show (fun _ => false : Config ι) ≤ σ from fun _ => Bool.false_le _)
    simpa using h1
  · have h1 := integral_mono hi (integrable_const _) fun σ =>
      mean_mono_boundary hβ Λ (monotone_allPlus B)
        (show σ ≤ (fun _ => true : Config ι) from fun _ => Bool.le_true _)
    simpa using h1

omit [DecidableEq ι] in
/-- The events `allPlus B` determine a probability measure. -/
private theorem ext_of_allPlus {μ ν : Measure (Config ι)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ B, μ (allPlus B) = ν (allPlus B)) : μ = ν := by
  refine ext_of_generate_finite (Set.range (allPlus (ι := ι))) ?_ ?_ ?_ (by simp)
  · refine le_antisymm (iSup_le fun x => ?_) (MeasurableSpace.generateFrom_le ?_)
    · refine Measurable.comap_le (@measurable_to_bool _ (MeasurableSpace.generateFrom _) _ ?_)
      refine MeasurableSpace.measurableSet_generateFrom ⟨{x}, ?_⟩
      ext τ
      simp [allPlus]
    · rintro _ ⟨B, rfl⟩
      exact measurableSet_allPlus B
  · rintro _ ⟨B, rfl⟩ _ ⟨C, rfl⟩ -
    refine ⟨B ∪ C, ?_⟩
    ext τ
    simp only [allPlus, mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
      fun h x hx => hx.elim (h.1 x) (h.2 x)⟩
  · rintro _ ⟨B, rfl⟩
    exact h B

/-- **Criterion for uniqueness.** For `β ≥ 0` the Ising model on `ℤᵈ` without external field has
exactly one Gibbs measure if and only if the spontaneous magnetisation is zero. This holds in every
dimension. -/
theorem existsUnique_iff_spontMag_eq_zero {β : ℝ} (hβ : 0 ≤ β) :
    (∃! μ : ProbabilityMeasure (Config ι),
      IsGibbsMeasure (isingSpec ι β) (μ : Measure (Config ι))) ↔ spontMag ι β = 0 := by
  obtain ⟨μ, ν, hμ, hν, hp, hm⟩ := exists_isGibbsMeasure_spontMag (ι := ι) hβ
  constructor
  · intro h
    obtain rfl := h.unique hμ hν
    have h1 := (hp 0).symm.trans (hm 0)
    linarith
  · intro h0
    refine ⟨μ, hμ, fun ρ hρ => Subtype.ext ?_⟩
    refine ext_of_allPlus (μ := (ρ : Measure (Config ι))) (ν := (μ : Measure (Config ι)))
      fun B => ?_
    have hlim : Filter.Tendsto (fun n => ∑ x ∈ B, boxMag β (cube ι n) x) Filter.atTop (𝓝 0) := by
      have h1 := tendsto_finsetSum B fun x _ => tendsto_boxMag (ι := ι) hβ x
      simpa only [h0, sum_const_zero] using h1
    have hle : |((ρ : Measure (Config ι)) (allPlus B)).toReal -
        ((μ : Measure (Config ι)) (allPlus B)).toReal| ≤ 0 :=
      ge_of_tendsto' hlim fun n => by
        have h1 := isGibbsMeasure_allPlus_mem hβ hρ (cube ι n) B
        have h2 := isGibbsMeasure_allPlus_mem hβ hμ (cube ι n) B
        have h3 := mean_allPlus_sub_le hβ (cube ι n) B
        exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hle (abs_nonneg _))))

/-- **Uniqueness is monotone in `β`.** If there is one Gibbs measure at `β'`, there is one at every
`β` with `0 ≤ β ≤ β'`. -/
theorem existsUnique_of_le {β β' : ℝ} (hβ : 0 ≤ β) (h : β ≤ β')
    (hu : ∃! μ : ProbabilityMeasure (Config ι),
      IsGibbsMeasure (isingSpec ι β') (μ : Measure (Config ι))) :
    ∃! μ : ProbabilityMeasure (Config ι),
      IsGibbsMeasure (isingSpec ι β) (μ : Measure (Config ι)) := by
  rw [existsUnique_iff_spontMag_eq_zero (hβ.trans h)] at hu
  rw [existsUnique_iff_spontMag_eq_zero hβ]
  exact le_antisymm ((spontMag_le_of_le hβ h).trans_eq hu) (spontMag_nonneg hβ)

/-! ### The critical value -/

/-- **The critical inverse temperature**: the supremum of the `β ≥ 0` with spontaneous magnetisation
zero. It is meant for dimension at least two. In dimension zero and one the set is not bounded and
the definition returns the junk value `0`. -/
def criticalBeta (ι : Type*) [Fintype ι] [DecidableEq ι] : ℝ :=
  sSup {β : ℝ | 0 ≤ β ∧ spontMag ι β = 0}

/-- In dimension one the spontaneous magnetisation is zero for every `β ≥ 0`. -/
theorem spontMag_dim_one {β : ℝ} (hβ : 0 ≤ β) : spontMag (Fin 1) β = 0 :=
  (existsUnique_iff_spontMag_eq_zero hβ).1 (IsingPhaseTransition.isingSpec_dim_one_existsUnique hβ)

/-- For `d ≥ 2` and `β ≥ 7/10` the spontaneous magnetisation is at least `1/50`. -/
theorem spontMag_ge [Nontrivial ι] {β : ℝ} (hβ : 7 / 10 ≤ β) : 1 / 50 ≤ spontMag ι β :=
  le_ciInf fun _ => (magnetisation_gap hβ _ _ 0).1

private theorem lt_of_spontMag_eq_zero [Nontrivial ι] {β : ℝ} (h : spontMag ι β = 0) :
    β < 7 / 10 := by
  by_contra hc
  have h1 := spontMag_ge (ι := ι) (not_lt.1 hc)
  rw [h] at h1
  norm_num at h1

private theorem bddAbove_critical [Nontrivial ι] :
    BddAbove {β : ℝ | 0 ≤ β ∧ spontMag ι β = 0} :=
  ⟨7 / 10, fun _ h => (lt_of_spontMag_eq_zero h.2).le⟩

/-- For `0 ≤ β ≤ 1 / (2 d)` the spontaneous magnetisation is zero. -/
theorem spontMag_eq_zero_of_le [Nonempty ι] {β : ℝ} (hβ : 0 ≤ β)
    (h : β ≤ 1 / (2 * Fintype.card ι)) : spontMag ι β = 0 :=
  (existsUnique_iff_spontMag_eq_zero hβ).1 (IsingPhaseTransition.isingSpec_existsUnique hβ
    (IsingPhaseTransition.mul_tanh_lt_one Fintype.card_pos h))

/-- For `d ≥ 2` the critical value lies between `1 / (2 d)` and `7/10`. -/
theorem criticalBeta_mem_Icc [Nontrivial ι] :
    criticalBeta ι ∈ Set.Icc (1 / (2 * Fintype.card ι) : ℝ) (7 / 10) := by
  have h1 : (1 / (2 * Fintype.card ι) : ℝ) ∈ {β : ℝ | 0 ≤ β ∧ spontMag ι β = 0} :=
    ⟨by positivity, spontMag_eq_zero_of_le (by positivity) le_rfl⟩
  exact ⟨le_csSup bddAbove_critical h1,
    csSup_le ⟨_, h1⟩ fun _ h => (lt_of_spontMag_eq_zero h.2).le⟩

/-- The critical value is the supremum of the `β ≥ 0` with exactly one Gibbs measure. -/
theorem criticalBeta_eq_sSup_existsUnique :
    criticalBeta ι = sSup {β : ℝ | 0 ≤ β ∧ ∃! μ : ProbabilityMeasure (Config ι),
      IsGibbsMeasure (isingSpec ι β) (μ : Measure (Config ι))} :=
  congrArg sSup (Set.ext fun _ =>
    and_congr_right fun h => (existsUnique_iff_spontMag_eq_zero h).symm)

/-- For `d ≥ 2` every `β ≥ 0` with `d tanh (2 β) < 1` is below the critical value. -/
theorem lt_criticalBeta [Nontrivial ι] {β : ℝ} (hβ : 0 ≤ β)
    (h : Fintype.card ι * Real.tanh (2 * β) < 1) : β < criticalBeta ι := by
  have hc : Continuous fun b : ℝ => Fintype.card ι * Real.tanh (2 * b) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact continuous_const.mul ((Real.continuous_sinh.comp (continuous_const_mul 2)).div
      (Real.continuous_cosh.comp (continuous_const_mul 2)) fun _ => (Real.cosh_pos _).ne')
  obtain ⟨b, hb, hlt⟩ := (((hc.tendsto β).eventually_lt_const h).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : Set.Ioi β ∈ 𝓝[>] β)).exists
  exact hlt.trans_le (le_csSup bddAbove_critical ⟨hβ.trans (le_of_lt hlt),
    (existsUnique_iff_spontMag_eq_zero (hβ.trans (le_of_lt hlt))).1
      (IsingPhaseTransition.isingSpec_existsUnique (hβ.trans (le_of_lt hlt)) hb)⟩)

/-- Below the critical value the spontaneous magnetisation is zero. -/
theorem spontMag_eq_zero_of_lt_criticalBeta [Nontrivial ι] {β : ℝ} (hβ : 0 ≤ β)
    (h : β < criticalBeta ι) : spontMag ι β = 0 := by
  have hne : {β : ℝ | 0 ≤ β ∧ spontMag ι β = 0}.Nonempty :=
    ⟨0, le_rfl, spontMag_eq_zero_of_le le_rfl (by positivity)⟩
  obtain ⟨β', ⟨-, h0⟩, hlt⟩ := exists_lt_of_lt_csSup hne h
  exact le_antisymm ((spontMag_le_of_le hβ hlt.le).trans_eq h0) (spontMag_nonneg hβ)

/-- Above the critical value the spontaneous magnetisation is positive. -/
theorem spontMag_pos_of_criticalBeta_lt [Nontrivial ι] {β : ℝ} (h : criticalBeta ι < β) :
    0 < spontMag ι β := by
  have hβ : 0 ≤ β := le_trans (by positivity) (criticalBeta_mem_Icc (ι := ι).1.trans h.le)
  exact (spontMag_nonneg hβ).lt_of_ne fun h0 =>
    h.not_ge (le_csSup bddAbove_critical ⟨hβ, h0.symm⟩)

/-- **The phase transition of the Ising model on `ℤᵈ`, `d ≥ 2`.** The critical value is larger
than `1 / (2 d)` and at most `7/10`. For `0 ≤ β` below it there is exactly one Gibbs measure. For
`β` above it there are at least two Gibbs measures, one with mean spin `m` at every site and one
with `-m` at every site, where `m > 0` is the spontaneous magnetisation. Nothing is said about the
critical value itself. -/
theorem ising_critical {d : ℕ} (hd : 2 ≤ d) :
    criticalBeta (Fin d) ∈ Set.Ioc (1 / (2 * d) : ℝ) (7 / 10) ∧
    (∀ β : ℝ, 0 ≤ β → β < criticalBeta (Fin d) → ∃! μ : ProbabilityMeasure (Config (Fin d)),
      IsGibbsMeasure (isingSpec (Fin d) β) (μ : Measure (Config (Fin d)))) ∧
    ∀ β : ℝ, criticalBeta (Fin d) < β → 0 < spontMag (Fin d) β ∧
      ∃ μ ν : ProbabilityMeasure (Config (Fin d)),
        IsGibbsMeasure (isingSpec (Fin d) β) (μ : Measure (Config (Fin d))) ∧
        IsGibbsMeasure (isingSpec (Fin d) β) (ν : Measure (Config (Fin d))) ∧
        (∀ x, ∫ τ, spin (τ x) ∂(μ : Measure (Config (Fin d))) = spontMag (Fin d) β) ∧
        ∀ x, ∫ τ, spin (τ x) ∂(ν : Measure (Config (Fin d))) = -spontMag (Fin d) β := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  have hmem : criticalBeta (Fin d) ∈ Set.Ioc (1 / (2 * d) : ℝ) (7 / 10) := by
    refine ⟨lt_criticalBeta (β := 1 / (2 * d)) (by positivity)
      (IsingPhaseTransition.mul_tanh_lt_one Fintype.card_pos ?_), criticalBeta_mem_Icc.2⟩
    rw [Fintype.card_fin]
  refine ⟨hmem, fun β h0 h => ?_, fun β h => ⟨spontMag_pos_of_criticalBeta_lt h, ?_⟩⟩
  · exact (existsUnique_iff_spontMag_eq_zero h0).2 (spontMag_eq_zero_of_lt_criticalBeta h0 h)
  · exact exists_isGibbsMeasure_spontMag
      ((by positivity : (0 : ℝ) ≤ 1 / (2 * d)).trans (hmem.1.trans h).le)

end

end SKEFTHawking.IsingCritical
