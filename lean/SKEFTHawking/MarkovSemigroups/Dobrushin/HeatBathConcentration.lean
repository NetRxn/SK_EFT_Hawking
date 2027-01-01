import SKEFTHawking.MarkovSemigroups.Dobrushin.Concentration
import SKEFTHawking.IsingInfluence

/-!
# Error bars for the time average of a heat-bath run

A run of the exact heat bath updates `n` sites with a finite spin space, one at a time and in a
fixed order. At each update the new spin is drawn from the single-site conditional law given the
current configuration. Let the influence matrix `C` have row sums and column sums at most `c < 1`,
and let `f` move by at most `δ i` when only the spin at `i` changes. Let `F` be the average of `f`
over the ends of `T ≥ 1` sweeps. From every starting configuration, for `t ≥ 0`,

* `P(|F - E F| ≥ t) ≤ 2 exp(-2 t² T (1 - c)² / ∑ δ i ^ 2)` (`sweepAverage_concentration`),
* `|E F - ∫ f dμ| ≤ (∑ δ i) c / (T (1 - c))` for a Gibbs measure `μ` (`sweepAverage_bias_le`).

`sweepAverage_gibbs_error` puts the two together, and `ising_magnetization_error` is the case of the
magnetization of the Ising model, inside the window `Δ tanh K < 1`. `ising_magnetization_run_bounds`
gives numbers for graphs of the size of the 64 by 64 torus.

The proof treats the record of all drawn values as one random element. Its law `recordLaw` is an
iterated finite kernel, and `recordLaw_singleton` gives the product formula. The value written at
update `u` is read by update `v` only if `u` is the last update of its site before `v`. This gives
the forward influence matrix `A` with `A v u ≤ C (s v) (s u)`, strictly lower triangular in time.

* Rows of `A` sum to at most `c` for every order of the updates, since each site has one last
  update.
* Columns of `A` sum to at most `c` if no site reads a written value twice before it is replaced
  (`ReadOnce`). A fixed order has this property (`readOnce_sweepOrder`). An order that changes
  between sweeps can break it, see `column_sum_changing_order` and
  `changing_order_exceeds_column_bound`.

Changing the value written at `u`, with the past fixed, moves the conditional mean of an observable
by at most `r u`, where `r = d + Aᵀ r` (`conditional_range`, `writeRange_eq`). The horizon is finite
and `r` is computed backwards in time. Hoeffding's lemma at each update then gives the tail.

In this library `influenceCoeff γ x y` is the influence of the spin at `y` on the law at `x`.

Scope. The results are for the exact heat bath in a fixed order. They do not cover hybrid Monte
Carlo, Metropolis updates or a random choice of sites. They hold only inside a proved Dobrushin
window. No autocorrelation time is estimated, and the constants are not claimed to be optimal.

Prior work: concentration under Dobrushin's condition is in C. Külske, Commun. Math. Phys. 239
(2003), and S. Chatterjee, *Concentration inequalities with exchangeable pairs* (2005). Error bounds
for time averages of Markov chains with a contraction are in A. Joulin and Y. Ollivier, Ann. Probab.
38 (2010). No novelty is claimed for the mathematics.
-/

namespace SKEFTHawking.MarkovSemigroups

open MeasureTheory ProbabilityTheory

noncomputable section

/-! ## Reads and overwrites in a sequence of updates -/

section Deterministic

variable {I : Type*}

/-- Time `u` is the last update of the site `s u` strictly before time `v`. -/
def LastWrite (s : ℕ → I) (u v : ℕ) : Prop := u < v ∧ ∀ w, u < w → w < v → s w ≠ s u

/-- If a site is updated at two times after `u`, the site `s u` is updated again after `u` and
before the second of them. Then no update site reads the value written at `u` twice. -/
def ReadOnce (s : ℕ → I) : Prop :=
  ∀ u v v', u < v → v < v' → s v = s v' → ∃ w, u < w ∧ w < v' ∧ s w = s u

open Classical in
/-- The forward influence matrix of a run of `N` updates. The entry `(v, u)` is `C (s v) (s u)` when
the value written at `u` is still in place at time `v`, and zero otherwise. -/
def forwardInfluence (C : I → I → ℝ) (s : ℕ → I) (N : ℕ) (v u : Fin N) : ℝ :=
  if LastWrite s u v then C (s v) (s u) else 0

/-- The matrix is strictly lower triangular in time. -/
theorem forwardInfluence_eq_zero (C : I → I → ℝ) (s : ℕ → I) (N : ℕ) {v u : Fin N} (h : v ≤ u) :
    forwardInfluence C s N v u = 0 :=
  ite_eq_right fun hl ↦ absurd hl.1 (not_lt.2 h)

/-- The forward influence matrix has nonnegative entries if `C` has. -/
theorem forwardInfluence_nonneg (C : I → I → ℝ) (hC : ∀ x y, 0 ≤ C x y) (s : ℕ → I) (N : ℕ)
    (v u : Fin N) : 0 ≤ forwardInfluence C s N v u := by
  unfold forwardInfluence
  split_ifs
  exacts [hC _ _, le_rfl]

variable [Fintype I]

/-- Rows. At time `v` each site has at most one last update, so the row sum is at most a row sum of
`C`. This holds for every order of the updates. -/
theorem forwardInfluence_row (C : I → I → ℝ) (hC : ∀ x y, 0 ≤ C x y) (c : ℝ)
    (hrow : ∀ x, ∑ y, C x y ≤ c) (s : ℕ → I) (N : ℕ) (v : Fin N) :
    ∑ u, forwardInfluence C s N v u ≤ c := by
  classical
  unfold forwardInfluence
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun u : Fin N ↦ s u)
      (Finset.univ.filter fun u : Fin N ↦ LastWrite s u v) := by
    intro u hu u' hu' h
    have hu : LastWrite s u v := by simpa using hu
    have hu' : LastWrite s u' v := by simpa using hu'
    rcases lt_trichotomy u u' with hlt | heq | hlt
    · exact absurd h.symm (hu.2 _ hlt hu'.1)
    · exact heq
    · exact absurd h (hu'.2 _ hlt hu.1)
  rw [← Finset.sum_image (f := fun y ↦ C (s v) y) hinj]
  exact (Finset.sum_le_univ_sum_of_nonneg fun y ↦ hC _ y).trans (hrow _)

/-- Columns. The value written at `u` is read at most once by each site, so the column sum is at
most a column sum of `C`. This step uses `ReadOnce`. -/
theorem forwardInfluence_col (C : I → I → ℝ) (hC : ∀ x y, 0 ≤ C x y) (c : ℝ)
    (hcol : ∀ y, ∑ x, C x y ≤ c) (s : ℕ → I) (hs : ReadOnce s) (N : ℕ) (u : Fin N) :
    ∑ v, forwardInfluence C s N v u ≤ c := by
  classical
  unfold forwardInfluence
  rw [← Finset.sum_filter]
  have key {v v' : Fin N} (hv : LastWrite s u v) (hv' : LastWrite s u v') (h : s v = s v') :
      ¬ v < v' := by
    intro hlt
    obtain ⟨w, hw, hw', he⟩ := hs u v v' hv.1 hlt h
    exact hv'.2 w hw hw' he
  have hinj : Set.InjOn (fun v : Fin N ↦ s v)
      (Finset.univ.filter fun v : Fin N ↦ LastWrite s u v) := by
    intro v hv v' hv' h
    have hv : LastWrite s u v := by simpa using hv
    have hv' : LastWrite s u v' := by simpa using hv'
    exact le_antisymm (not_lt.1 (key hv' hv h.symm)) (not_lt.1 (key hv hv' h))
  rw [← Finset.sum_image (f := fun x ↦ C x (s u)) hinj]
  exact (Finset.sum_le_univ_sum_of_nonneg fun x ↦ hC x _).trans (hcol _)

/-- The site sequence of sweeps in the fixed order `e`. Update `k * n + i` is at the site `e i`. -/
def sweepOrder {n : ℕ} [NeZero n] (e : Fin n ≃ I) (t : ℕ) : I := e (Fin.ofNat n t)

omit [Fintype I] in
/-- Sweeps in a fixed order read each written value at most once per site. -/
theorem readOnce_sweepOrder {n : ℕ} [NeZero n] (e : Fin n ≃ I) : ReadOnce (sweepOrder e) := by
  intro u v v' huv hvv' h
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hmod : v % n = v' % n := congrArg Fin.val (e.injective h)
  have hle : v + n ≤ v' := by
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hvv'.le).1 hmod
    have : k ≠ 0 := by rintro rfl; omega
    have : n * 1 ≤ n * k := Nat.mul_le_mul_left n (Nat.pos_of_ne_zero this)
    omega
  have hvu := Nat.mod_lt (v - u) hn
  have hd := Nat.div_add_mod (v - u) n
  -- the first time from `v` on that is congruent to `u`
  rcases Nat.eq_zero_or_pos ((v - u) % n) with h0 | h0
  · refine ⟨v, huv, hvv', congrArg e (Fin.ext ?_)⟩
    change v % n = u % n
    rw [show v = u + n * ((v - u) / n) by omega, Nat.add_mul_mod_self_left]
  · refine ⟨u + n * ((v - u) / n + 1), by rw [mul_add]; omega, by rw [mul_add]; omega,
      congrArg e (Fin.ext ?_)⟩
    change (u + n * ((v - u) / n + 1)) % n = u % n
    rw [Nat.add_mul_mod_self_left]

/-- A changing order breaks the column bound. Sweep the sites `0, 1` and then `1, 0`. Site `1` reads
the value first written at site `0` twice, and the influence `C 1 0` enters the column twice. -/
theorem column_sum_changing_order (C : Fin 2 → Fin 2 → ℝ) :
    ∑ v, forwardInfluence C (fun t ↦ if t = 0 ∨ t = 3 then 0 else 1) 4 v 0 =
      2 * C 1 0 + C 0 0 := by
  have h (v : Fin 4) (hv : v ≠ 0) :
      LastWrite (fun t ↦ if t = 0 ∨ t = 3 then (0 : Fin 2) else 1) (0 : Fin 4) v := by
    refine ⟨Fin.pos_of_ne_zero hv, fun w hw hwv ↦ ?_⟩
    have := v.isLt
    have hw : 0 < w := hw
    have h3 : ¬ (w = 0 ∨ w = 3) := by omega
    simp [h3]
  rw [Fin.sum_univ_four, forwardInfluence_eq_zero _ _ _ le_rfl]
  unfold forwardInfluence
  rw [ite_eq_left (h 1 (by decide)), ite_eq_left (h 2 (by decide)), ite_eq_left (h 3 (by decide))]
  simp
  ring

/-- The matrix with rows `(0, 1/2)` and `(1/2, 0)` has row and column sums `1/2`, but for the
changing order of `column_sum_changing_order` a column of its forward influence matrix sums to one.
So the conclusion of `forwardInfluence_col` is false there with `c = 1/2`. Only this step of the
proof fails for such an order; the tail bound itself is not refuted. -/
theorem changing_order_exceeds_column_bound :
    let C : Fin 2 → Fin 2 → ℝ := ![![0, 1 / 2], ![1 / 2, 0]]
    (∀ x, ∑ y, C x y ≤ 1 / 2) ∧ (∀ y, ∑ x, C x y ≤ 1 / 2) ∧
      ∑ v, forwardInfluence C (fun t ↦ if t = 0 ∨ t = 3 then 0 else 1) 4 v 0 = 1 := by
  refine ⟨fun x ↦ ?_, fun y ↦ ?_, ?_⟩
  · fin_cases x <;> simp
  · fin_cases y <;> simp
  · rw [column_sum_changing_order]
    simp

/-! ### The sensitivity recursion -/

variable [DecidableEq I]

/-- Bound on the change of a mean over the updates at times `m, …, m + N - 1` when the starting spin
at `x` changes, for an observable that moves by at most `d t` with the value written at `t`. -/
def startSens (C : I → I → ℝ) (s : ℕ → I) (d : ℕ → ℝ) : ℕ → ℕ → I → ℝ
  | 0, _, _ => 0
  | N + 1, m, x => C (s m) x * (d m + startSens C s d N (m + 1) (s m)) +
      if x = s m then 0 else startSens C s d N (m + 1) x

/-- Bound on the change of the conditional mean when the value written at time `u` changes, for a
run that ends at time `E`. -/
def writeRange (C : I → I → ℝ) (s : ℕ → I) (d : ℕ → ℝ) (E u : ℕ) : ℝ :=
  d u + startSens C s d (E - 1 - u) (u + 1) (s u)

omit [Fintype I] in
lemma writeRange_first (C : I → I → ℝ) (s : ℕ → I) (d : ℕ → ℝ) (N m : ℕ) :
    writeRange C s d (m + (N + 1)) m = d m + startSens C s d N (m + 1) (s m) := by
  rw [writeRange, show m + (N + 1) - 1 - m = N by omega]

omit [Fintype I] in
lemma startSens_nonneg (C : I → I → ℝ) (hC : ∀ x y, 0 ≤ C x y) (s : ℕ → I) (d : ℕ → ℝ)
    (hd : ∀ t, 0 ≤ d t) (N : ℕ) : ∀ m x, 0 ≤ startSens C s d N m x := by
  induction N with
  | zero => exact fun _ _ ↦ le_rfl
  | succ N ih =>
    intro m x
    refine add_nonneg (mul_nonneg (hC _ _) (add_nonneg (hd m) (ih _ _))) ?_
    split_ifs
    exacts [le_rfl, ih _ _]

omit [Fintype I] in
/-- The starting spin at `x` is felt through the reads that come before the first update
of `x`. -/
lemma startSens_eq_sum (C : I → I → ℝ) (s : ℕ → I) (d : ℕ → ℝ) (x : I) (N : ℕ) : ∀ m,
    startSens C s d N m x = ∑ v ∈ Finset.Ico m (m + N),
      open Classical in if ∀ w, m ≤ w → w < v → s w ≠ x then
        C (s v) x * writeRange C s d (m + N) v else 0 := by
  classical
  induction N with
  | zero => intro m; simp [startSens]
  | succ N ih =>
    intro m
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), ite_eq_left (by omega), writeRange_first,
      startSens, ih (m + 1), show m + 1 + N = m + (N + 1) by omega]
    congr 1
    by_cases hx : x = s m
    · rw [ite_eq_left hx]
      refine (Finset.sum_eq_zero fun v hv ↦ ite_eq_right fun h ↦ ?_).symm
      exact h m le_rfl (Finset.mem_Ico.1 hv).1 hx.symm
    · rw [ite_eq_right hx]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      congr 1
      refine propext ⟨fun h w hw hv ↦ ?_, fun h w hw hv ↦ h w (by omega) hv⟩
      rcases hw.eq_or_lt with rfl | hlt
      exacts [fun he ↦ hx he.symm, h w hlt hv]

omit [Fintype I] in
/-- The ranges solve `r = d + Aᵀ r` for the forward influence matrix `A`. The horizon is finite, so
there is no question of convergence. -/
theorem writeRange_eq (C : I → I → ℝ) (s : ℕ → I) (d : ℕ → ℝ) (N : ℕ) (u : Fin N) :
    writeRange C s d N u =
      d u + ∑ v : Fin N, forwardInfluence C s N v u * writeRange C s d N v := by
  classical
  have hu := u.isLt
  conv_lhs => rw [writeRange, startSens_eq_sum, show (u : ℕ) + 1 + (N - 1 - u) = N by omega]
  congr 1
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun v ↦
    (if LastWrite s u v then C (s v) (s u) else 0) * writeRange C s d N v) N).symm
  refine Eq.trans ?_ (Finset.sum_subset (s₁ := Finset.Ico ((u : ℕ) + 1) N) ?_ ?_)
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv := Finset.mem_Ico.1 hv
    have : LastWrite s u v ↔ ∀ w, (u : ℕ) + 1 ≤ w → w < v → s w ≠ s u :=
      ⟨fun h ↦ h.2, fun h ↦ ⟨hv.1, h⟩⟩
    simp only [this, ite_mul, zero_mul]
  · intro v hv
    exact Finset.mem_range.2 (Finset.mem_Ico.1 hv).2
  · intro v hv hv'
    have hv := Finset.mem_range.1 hv
    rw [ite_eq_right fun h ↦ hv' (Finset.mem_Ico.2 ⟨h.1, hv⟩), zero_mul]

/-- Row and column sums at most `c < 1` give `∑ r u ^ 2 ≤ ∑ d u ^ 2 / (1 - c) ^ 2`, whatever the
number of updates. -/
theorem sum_sq_writeRange_le (C : I → I → ℝ) (hC : ∀ x y, 0 ≤ C x y) (c : ℝ) (hc : 0 ≤ c)
    (hc₁ : c < 1) (hrow : ∀ x, ∑ y, C x y ≤ c) (hcol : ∀ y, ∑ x, C x y ≤ c) (s : ℕ → I)
    (hs : ReadOnce s) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (N : ℕ) :
    ∑ u : Fin N, writeRange C s d N u ^ 2 ≤ (∑ u : Fin N, d u ^ 2) / (1 - c) ^ 2 :=
  sum_sq_le_of_row_col (forwardInfluence C s N) c (forwardInfluence_nonneg C hC s N) hc hc₁
    (forwardInfluence_row C hC c hrow s N) (forwardInfluence_col C hC c hcol s hs N)
    (fun u ↦ d u) (fun u ↦ writeRange C s d N u)
    (fun _ ↦ add_nonneg (hd _) (startSens_nonneg C hC s d hd _ _ _))
    fun u ↦ (writeRange_eq C s d N u).le

end Deterministic

/-! ## The law of the record -/

section Finite

variable {α β : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Two means of `g` differ by at most the range of `g` times the total variation distance. -/
lemma abs_integral_sub_le_tvDist (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (g : α → ℝ) (R : ℝ) (hg : ∀ v v', |g v - g v'| ≤ R) :
    |∫ v, g v ∂μ - ∫ v, g v ∂ν| ≤ R * tvDist μ ν := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure μ
  obtain ⟨v₀, hv₀⟩ := Finite.exists_min g
  have h := tv_integral_bound μ ν (fun v ↦ g v - g v₀) (measurable_of_finite _) R
    ((abs_nonneg _).trans (hg v₀ v₀)) Integrable.of_finite Integrable.of_finite
    (fun v ↦ sub_nonneg.2 (hv₀ v)) (fun v ↦ (le_abs_self _).trans (hg v v₀)) (tvDist μ ν)
    (tvDist_nonneg _ _) (abs_toReal_sub_le_tvDist μ ν)
  simpa only [integral_sub Integrable.of_finite Integrable.of_finite, integral_const,
    probReal_univ, one_smul, sub_sub_sub_cancel_right] using h

variable [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]

/-- Integration against a mixture over a finite space. -/
lemma integral_bind_of_finite (μ : Measure α) [IsProbabilityMeasure μ] (κ : α → Measure β)
    [∀ a, IsProbabilityMeasure (κ a)] (F : β → ℝ) :
    ∫ b, F b ∂μ.bind κ = ∫ a, ∫ b, F b ∂κ a ∂μ := by
  have hκ : AEMeasurable κ μ := (measurable_of_finite κ).aemeasurable
  have := isProbabilityMeasure_bind hκ (ae_of_all _ fun a ↦ inferInstance)
  have h (b : β) : (μ.bind κ).real {b} = ∑ a, μ.real {a} * (κ a).real {b} := by
    rw [Measure.real, Measure.bind_apply (measurableSet_singleton b) hκ, lintegral_fintype,
      ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [ENNReal.toReal_mul, mul_comm]; rfl
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  simp only [h, integral_fintype Integrable.of_finite, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_assoc _ _ _

end Finite

section Law

variable {I S : Type*} [DecidableEq I] [MeasurableSpace S]

/-- The heat-bath law of the new spin at `i`, given the current configuration `σ`. -/
def siteLaw (γ : GibbsSpec I S) (i : I) (σ : SpinConfig I S) : Measure S :=
  marginalAtSite (γ.condDist {i} σ) i

instance siteLaw_isProbabilityMeasure (γ : GibbsSpec I S) (i : I) (σ : SpinConfig I S) :
    IsProbabilityMeasure (siteLaw γ i σ) := by unfold siteLaw; infer_instance

/-- The law of the record of `N` heat-bath updates at the times `m, …, m + N - 1` started from `σ`.
At time `t` the spin at `s t` is replaced by a draw from the heat-bath law given the current
configuration. The record lists the drawn values. -/
def recordLaw (γ : GibbsSpec I S) (s : ℕ → I) :
    (N : ℕ) → ℕ → SpinConfig I S → Measure (Fin N → S)
  | 0, _, _ => Measure.dirac Fin.elim0
  | N + 1, m, σ => (siteLaw γ (s m) σ).bind fun v ↦
      (recordLaw γ s N (m + 1) (Function.update σ (s m) v)).map
        fun w ↦ (Fin.cons v w : Fin (N + 1) → S)

omit [MeasurableSpace S] in
/-- The configuration after `j` updates of a run that starts from `σ` at time `m` and draws the
values `w`. -/
def stateAt (s : ℕ → I) (m : ℕ) (σ : SpinConfig I S) {N : ℕ} (w : Fin N → S) :
    ℕ → SpinConfig I S
  | 0 => σ
  | j + 1 => if h : j < N then Function.update (stateAt s m σ w j) (s (m + j)) (w ⟨j, h⟩)
      else stateAt s m σ w j

omit [MeasurableSpace S] in
lemma stateAt_cons (s : ℕ → I) (m : ℕ) (σ : SpinConfig I S) {N : ℕ} (v : S) (w : Fin N → S)
    (j : ℕ) : stateAt s m σ (Fin.cons v w : Fin (N + 1) → S) (j + 1) =
      stateAt s (m + 1) (Function.update σ (s m) v) w j := by
  induction j with
  | zero => simp [stateAt]
  | succ j ih =>
    rw [stateAt, ih]
    conv_rhs => rw [stateAt]
    by_cases h : j < N
    · rw [dite_eq_left (Nat.succ_lt_succ h), dite_eq_left h, show m + (j + 1) = m + 1 + j by omega]
      rfl
    · rw [dite_eq_right (by omega), dite_eq_right h]

omit [MeasurableSpace S] in
/-- The spin at `x` after `j` updates depends only on the value written by the last update
of `x`. -/
lemma stateAt_congr (s : ℕ → I) (m : ℕ) (σ : SpinConfig I S) {N : ℕ} (w w' : Fin N → S) (x : I)
    (j : ℕ) (h : ∀ t (ht : t < N), t < j → s (m + t) = x →
      (∀ t', t < t' → t' < j → t' < N → s (m + t') ≠ x) → w ⟨t, ht⟩ = w' ⟨t, ht⟩) :
    stateAt s m σ w j x = stateAt s m σ w' j x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [stateAt, stateAt]
    by_cases hj : j < N
    · rw [dite_eq_left hj, dite_eq_left hj]
      by_cases hx : x = s (m + j)
      · subst hx
        rw [Function.update_self, Function.update_self]
        exact h j hj j.lt_succ_self rfl fun t' h₁ h₂ ↦ by omega
      · rw [Function.update_of_ne hx, Function.update_of_ne hx]
        refine ih fun t ht htj hs hl ↦ h t ht (by omega) hs fun t' h₁ h₂ h₃ ↦ ?_
        rcases (Nat.lt_succ_iff.1 h₂).eq_or_lt with rfl | hlt
        exacts [fun he ↦ hx he.symm, hl t' h₁ hlt h₃]
    · rw [dite_eq_right hj, dite_eq_right hj]
      exact ih fun t ht htj hs hl ↦ h t ht (by omega) hs fun t' h₁ h₂ h₃ ↦
        hl t' h₁ (by omega) h₃

omit [MeasurableSpace S] in
/-- A written value stays in the configuration until the next update of the same site. -/
lemma stateAt_write (s : ℕ → I) (m : ℕ) (σ : SpinConfig I S) {N : ℕ} (w : Fin N → S) (t : ℕ)
    (ht : t < N) (j : ℕ) (htj : t < j)
    (h : ∀ t', t < t' → t' < j → s (m + t') ≠ s (m + t)) :
    stateAt s m σ w j (s (m + t)) = w ⟨t, ht⟩ := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [stateAt]
    rcases (Nat.lt_succ_iff.1 htj).eq_or_lt with rfl | hlt
    · rw [dite_eq_left ht, Function.update_self]
    · have hi := ih hlt fun t' h₁ h₂ ↦ h t' h₁ (by omega)
      split_ifs with hj
      · rw [Function.update_of_ne (h j hlt j.lt_succ_self).symm, hi]
      · exact hi

variable [Fintype S] [MeasurableSingletonClass S]

instance recordLaw_isProbabilityMeasure (γ : GibbsSpec I S) (s : ℕ → I) (N m : ℕ)
    (σ : SpinConfig I S) : IsProbabilityMeasure (recordLaw γ s N m σ) := by
  induction N generalizing m σ with
  | zero => unfold recordLaw; infer_instance
  | succ N ih =>
    unfold recordLaw
    refine isProbabilityMeasure_bind (measurable_of_finite _).aemeasurable (ae_of_all _ fun v ↦ ?_)
    have := ih (m + 1) (Function.update σ (s m) v)
    exact Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable

/-- Averaging over the first drawn value. -/
lemma integral_recordLaw_succ (γ : GibbsSpec I S) (s : ℕ → I) (N m : ℕ) (σ : SpinConfig I S)
    (F : (Fin (N + 1) → S) → ℝ) :
    ∫ w, F w ∂recordLaw γ s (N + 1) m σ =
      ∫ v, ∫ w, F (Fin.cons v w) ∂recordLaw γ s N (m + 1) (Function.update σ (s m) v)
        ∂siteLaw γ (s m) σ := by
  have (v : S) : IsProbabilityMeasure ((recordLaw γ s N (m + 1) (Function.update σ (s m) v)).map
      fun w ↦ (Fin.cons v w : Fin (N + 1) → S)) :=
    Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable
  rw [recordLaw, integral_bind_of_finite]
  exact integral_congr_ae (ae_of_all _ fun v ↦ integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite F).aestronglyMeasurable)

/-- **Product formula.** The probability of a record is the product over the updates of the
heat-bath probability of the drawn value, given the configuration just before the update. -/
theorem recordLaw_singleton (γ : GibbsSpec I S) (s : ℕ → I) (N m : ℕ) (σ : SpinConfig I S)
    (w : Fin N → S) : (recordLaw γ s N m σ).real {w} =
      ∏ t : Fin N, (siteLaw γ (s (m + t)) (stateAt s m σ w t)).real {w t} := by
  classical
  induction N generalizing m σ with
  | zero =>
    have : ({w} : Set (Fin 0 → S)) = Set.univ := Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
    rw [this, probReal_univ, Finset.univ_eq_empty, Finset.prod_empty]
  | succ N ih =>
    obtain ⟨v, w, rfl⟩ : ∃ v w', w = (Fin.cons v w' : Fin (N + 1) → S) :=
      ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    have hind (ρ : Measure (Fin N → S)) (v' : S) :
        ∫ w', ({(Fin.cons v w : Fin (N + 1) → S)} : Set (Fin (N + 1) → S)).indicator
          (1 : (Fin (N + 1) → S) → ℝ) (Fin.cons v' w') ∂ρ =
        ({v} : Set S).indicator (fun _ ↦ ρ.real {w}) v' := by
      by_cases hv : v' = v
      · subst hv
        rw [Set.indicator_of_mem (Set.mem_singleton _), ← integral_indicator_one
          (measurableSet_singleton w)]
        refine integral_congr_ae (ae_of_all _ fun w' ↦ ?_)
        simp [Set.indicator_apply]
      · rw [Set.indicator_of_notMem hv]
        simp [Fin.cons_inj, hv]
    rw [← integral_indicator_one (measurableSet_singleton _), integral_recordLaw_succ]
    simp only [hind]
    have hv (v' : S) : ({v} : Set S).indicator (fun _ ↦
        (recordLaw γ s N (m + 1) (Function.update σ (s m) v')).real {w}) v' =
        ({v} : Set S).indicator (fun _ ↦
          (recordLaw γ s N (m + 1) (Function.update σ (s m) v)).real {w}) v' := by
      by_cases h : v' = v
      · rw [h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    simp only [hv]
    rw [integral_indicator_const _ (measurableSet_singleton v), smul_eq_mul, ih,
      Fin.prod_univ_succ]
    congr 1
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [Fin.val_succ, stateAt_cons, show m + ((t : ℕ) + 1) = m + 1 + t by omega, Fin.cons_succ]

end Law

/-! ## Error bars for functions of the record -/

section Concentration

variable {I S : Type*} [DecidableEq I] [Fintype I] [MeasurableSpace S] (γ : GibbsSpec I S)

/-- **Forward influence.** Two records that agree except for the value written at `u` give
heat-bath laws at time `v` whose total variation distance is at most the entry `(v, u)` of the
forward influence matrix. This explains the matrix; the proof of `record_concentration` does not use
it. -/
theorem tvDist_siteLaw_le_forwardInfluence (s : ℕ → I) (σ : SpinConfig I S) {N : ℕ}
    (u v : Fin N) (w w' : Fin N → S) (h : ∀ t, t ≠ u → w t = w' t) :
    tvDist (siteLaw γ (s v) (stateAt s 0 σ w v)) (siteLaw γ (s v) (stateAt s 0 σ w' v)) ≤
      forwardInfluence (influenceCoeff γ) s N v u := by
  classical
  refine (tvDist_marginal_le_influenceCoeff_sum γ (s v) _ _).trans ?_
  have hx (x : I) (hx : stateAt s 0 σ w v x ≠ stateAt s 0 σ w' v x) :
      x = s u ∧ LastWrite s u v := by
    by_contra hn
    refine hx (stateAt_congr s 0 σ w w' x v fun t ht htv hs hl ↦ h _ fun he ↦ hn ?_)
    subst he
    rw [zero_add] at hs
    exact ⟨hs.symm, htv, fun t' h₁ h₂ ↦ by
      have := hl t' h₁ h₂ (h₂.trans v.isLt)
      rwa [zero_add, ← hs] at this⟩
  unfold forwardInfluence
  split_ifs with hl
  · rw [Finset.sum_eq_single (s u)]
    · split_ifs
      exacts [by rw [mul_zero]; exact influenceCoeff_nonneg _ _ _, (mul_one _).le]
    · intro x _ hne
      rw [ite_eq_left (not_not.1 fun hd ↦ hne (hx x hd).1), mul_zero]
    · exact fun hn ↦ absurd (Finset.mem_univ _) hn
  · refine Finset.sum_nonpos fun x _ ↦ ?_
    rw [ite_eq_left (not_not.1 fun hd ↦ hl (hx x hd).2), mul_zero]

variable [Fintype S] [MeasurableSingletonClass S]

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] [DecidableEq I] [Fintype I] in
lemma oscillation_cons {N m : ℕ} {F : (Fin (N + 1) → S) → ℝ} {d : ℕ → ℝ}
    (hF : SiteOscillationBound F fun t ↦ d (m + t)) (v : S) :
    SiteOscillationBound (fun w : Fin N → S ↦ F (Fin.cons v w)) fun t ↦ d (m + 1 + t) := by
  intro t w w' h
  have h' := hF t.succ (Fin.cons v w) (Fin.cons v w') fun j hj ↦ by
    induction j using Fin.cases with
    | zero => rfl
    | succ i => exact h i fun he ↦ hj (congrArg Fin.succ he)
  change _ ≤ d (m + 1 + t)
  rwa [show m + 1 + (t : ℕ) = m + (t.succ : ℕ) by rw [Fin.val_succ]; omega]

/-- Changing the first drawn value moves the mean of the rest of the run by at most `d m` plus the
sensitivity to the spin just written. The hypothesis is the bound for the remaining updates. -/
lemma first_value_range (s : ℕ → I) (N m : ℕ) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t)
    (H : ∀ F : (Fin N → S) → ℝ, SiteOscillationBound F (fun t ↦ d (m + 1 + t)) →
      ∀ σ τ : SpinConfig I S, |∫ w, F w ∂recordLaw γ s N (m + 1) σ -
        ∫ w, F w ∂recordLaw γ s N (m + 1) τ| ≤ ∑ x, open Classical in
          if σ x = τ x then 0 else startSens (influenceCoeff γ) s d N (m + 1) x)
    (F : (Fin (N + 1) → S) → ℝ) (hF : SiteOscillationBound F fun t ↦ d (m + t))
    (σ : SpinConfig I S) (v v' : S) :
    |∫ w, F (Fin.cons v w) ∂recordLaw γ s N (m + 1) (Function.update σ (s m) v) -
      ∫ w, F (Fin.cons v' w) ∂recordLaw γ s N (m + 1) (Function.update σ (s m) v')| ≤
      d m + startSens (influenceCoeff γ) s d N (m + 1) (s m) := by
  classical
  set ρ := recordLaw γ s N (m + 1) (Function.update σ (s m) v)
  refine (_root_.abs_sub_le _ (∫ w, F (Fin.cons v' w) ∂ρ) _).trans (add_le_add ?_ ?_)
  · rw [← integral_sub Integrable.of_finite Integrable.of_finite]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono (g := fun _ ↦ d m) Integrable.of_finite Integrable.of_finite
      fun w ↦ ?_).trans (le_of_eq (by simp))
    refine hF 0 _ _ fun j hj ↦ ?_
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
    rfl
  · refine (H _ (oscillation_cons hF v') _ _).trans ?_
    rw [Finset.sum_eq_single (s m)]
    · split_ifs
      exacts [startSens_nonneg _ (influenceCoeff_nonneg γ) s d hd _ _ _, le_rfl]
    · intro x _ hx
      rw [Function.update_of_ne hx, Function.update_of_ne hx, ite_eq_left rfl]
    · exact fun hn ↦ absurd (Finset.mem_univ _) hn

/-- The mean of an observable of the record, as a function of the starting configuration. Changing
the starting spin at `x` moves it by at most `startSens … x`. -/
theorem start_sensitivity (s : ℕ → I) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (N : ℕ) :
    ∀ (m : ℕ) (F : (Fin N → S) → ℝ), SiteOscillationBound F (fun t ↦ d (m + t)) →
      ∀ σ τ : SpinConfig I S, |∫ w, F w ∂recordLaw γ s N m σ - ∫ w, F w ∂recordLaw γ s N m τ| ≤
        ∑ x, open Classical in
          if σ x = τ x then 0 else startSens (influenceCoeff γ) s d N m x := by
  classical
  induction N with
  | zero => intro m F _ σ τ; simp [recordLaw, startSens]
  | succ N ih =>
    intro m F hF σ τ
    have hC := influenceCoeff_nonneg γ
    set R := d m + startSens (influenceCoeff γ) s d N (m + 1) (s m) with hR
    have hR₀ : 0 ≤ R := add_nonneg (hd m) (startSens_nonneg _ hC s d hd _ _ _)
    rw [integral_recordLaw_succ, integral_recordLaw_succ]
    set g : SpinConfig I S → S → ℝ := fun σ v ↦
      ∫ w, F (Fin.cons v w) ∂recordLaw γ s N (m + 1) (Function.update σ (s m) v) with hg
    have h₁ : |∫ v, g σ v ∂siteLaw γ (s m) σ - ∫ v, g σ v ∂siteLaw γ (s m) τ| ≤
        ∑ x, if σ x = τ x then 0 else influenceCoeff γ (s m) x * R := by
      refine (abs_integral_sub_le_tvDist _ _ (g σ) R
        (first_value_range γ s N m d hd (ih (m + 1)) F hF σ)).trans ?_
      refine (mul_le_mul_of_nonneg_left
        (tvDist_marginal_le_influenceCoeff_sum γ (s m) σ τ) hR₀).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> ring
    have h₂ : |∫ v, g σ v ∂siteLaw γ (s m) τ - ∫ v, g τ v ∂siteLaw γ (s m) τ| ≤
        ∑ x, if σ x = τ x then 0 else
          if x = s m then 0 else startSens (influenceCoeff γ) s d N (m + 1) x := by
      rw [← integral_sub Integrable.of_finite Integrable.of_finite]
      refine abs_integral_le_integral_abs.trans ?_
      refine (integral_mono (g := fun _ ↦ ∑ x, if σ x = τ x then 0 else
        if x = s m then 0 else startSens (influenceCoeff γ) s d N (m + 1) x)
        Integrable.of_finite Integrable.of_finite fun v ↦ ?_).trans (le_of_eq (by simp))
      refine (ih (m + 1) _ (oscillation_cons hF v) _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
      by_cases hx : x = s m
      · subst hx; simp
      · rw [Function.update_of_ne hx, Function.update_of_ne hx, ite_eq_right hx]
    refine (_root_.abs_sub_le _ (∫ v, g σ v ∂siteLaw γ (s m) τ) _).trans
      ((add_le_add h₁ h₂).trans (le_of_eq ?_))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : σ x = τ x
    · simp only [ite_eq_left hx, add_zero]
    · simp only [ite_eq_right hx, startSens, hR]

/-- **Conditional range.** Suppose the updates before time `m` are fixed and have led to the
configuration `σ`. Changing the value `v` written at time `m` moves the conditional mean of an
observable of the remaining record by at most `r m`, where `r = d + Aᵀ r` by `writeRange_eq`. -/
theorem conditional_range (s : ℕ → I) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (N m : ℕ)
    (F : (Fin (N + 1) → S) → ℝ) (hF : SiteOscillationBound F fun t ↦ d (m + t))
    (σ : SpinConfig I S) (v v' : S) :
    |∫ w, F (Fin.cons v w) ∂recordLaw γ s N (m + 1) (Function.update σ (s m) v) -
      ∫ w, F (Fin.cons v' w) ∂recordLaw γ s N (m + 1) (Function.update σ (s m) v')| ≤
      writeRange (influenceCoeff γ) s d (m + (N + 1)) m := by
  rw [writeRange_first]
  exact first_value_range γ s N m d hd (start_sensitivity γ s d hd N (m + 1)) F hF σ v v'

/-- Exponential moments of an observable `F` of the record. From any starting configuration
`E exp(a (F - E F)) ≤ exp(a² ∑ r u ^ 2 / 8)`, where the sum runs over the updates and `r` is
`writeRange`. -/
theorem record_exp_moment_le (s : ℕ → I) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (a : ℝ) (N : ℕ) :
    ∀ (m : ℕ) (F : (Fin N → S) → ℝ), SiteOscillationBound F (fun t ↦ d (m + t)) →
      ∀ σ : SpinConfig I S,
        ∫ w, Real.exp (a * (F w - ∫ w', F w' ∂recordLaw γ s N m σ)) ∂recordLaw γ s N m σ ≤
          Real.exp (a ^ 2 * (∑ u ∈ Finset.Ico m (m + N),
            writeRange (influenceCoeff γ) s d (m + N) u ^ 2) / 8) := by
  induction N with
  | zero => intro m F _ σ; simp [recordLaw]
  | succ N ih =>
    intro m F hF σ
    set r := writeRange (influenceCoeff γ) s d (m + (N + 1)) with hr
    set ρ := siteLaw γ (s m) σ
    set g : S → ℝ := fun v ↦
      ∫ w, F (Fin.cons v w) ∂recordLaw γ s N (m + 1) (Function.update σ (s m) v) with hg
    have hrange : ∀ v v', |g v - g v'| ≤ r m := conditional_range γ s d hd N m F hF σ
    rw [integral_recordLaw_succ, integral_recordLaw_succ]
    change ∫ v, ∫ w, Real.exp (a * (F (Fin.cons v w) - ∫ v, g v ∂ρ)) ∂_ ∂ρ ≤ _
    set M := ∫ v, g v ∂ρ
    set K := Real.exp (a ^ 2 * (∑ u ∈ Finset.Ico (m + 1) (m + (N + 1)), r u ^ 2) / 8) with hK
    have hstep (v : S) : ∫ w, Real.exp (a * (F (Fin.cons v w) - M))
        ∂recordLaw γ s N (m + 1) (Function.update σ (s m) v) ≤ Real.exp (a * (g v - M)) * K := by
      have hI := ih (m + 1) _ (oscillation_cons hF v) (Function.update σ (s m) v)
      rw [show m + 1 + N = m + (N + 1) by omega] at hI
      have hsplit (w : Fin N → S) : Real.exp (a * (F (Fin.cons v w) - M)) =
          Real.exp (a * (g v - M)) * Real.exp (a * (F (Fin.cons v w) - g v)) := by
        rw [← Real.exp_add]; congr 1; ring
      simp_rw [hsplit]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hI (Real.exp_pos _).le
    have : Nonempty S := nonempty_of_isProbabilityMeasure ρ
    obtain ⟨v₀, hv₀⟩ := Finite.exists_min g
    have hmem : ∀ᵐ v ∂ρ, g v ∈ Set.Icc (g v₀) (g v₀ + r m) := ae_of_all _ fun v ↦
      ⟨hv₀ v, by linarith [(le_abs_self _).trans (hrange v v₀)]⟩
    have hoeff := (hasSubgaussianMGF_of_mem_Icc (μ := ρ) (X := g)
      (measurable_of_finite g).aemeasurable hmem).mgf_le a
    have hoeff' : ∫ v, Real.exp (a * (g v - M)) ∂ρ ≤ Real.exp (a ^ 2 * r m ^ 2 / 8) := by
      refine hoeff.trans (le_of_eq ?_)
      congr 1
      push_cast
      rw [add_sub_cancel_left, div_pow, Real.norm_eq_abs, sq_abs]
      ring
    refine (integral_mono Integrable.of_finite Integrable.of_finite hstep).trans ?_
    rw [integral_mul_const]
    refine (mul_le_mul_of_nonneg_right hoeff' (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add, Finset.sum_eq_sum_Ico_succ_bot (show m < m + (N + 1) by omega)
      (fun u ↦ r u ^ 2)]
    congr 1; ring

variable (c : ℝ) (hc : 0 ≤ c) (hc₁ : c < 1) (hrow : ∀ x, ∑ y, influenceCoeff γ x y ≤ c)
  (hcol : ∀ y, ∑ x, influenceCoeff γ x y ≤ c)

include hc hc₁ hrow hcol

/-- **Error bar for a run.** Let the influence matrix have row and column sums at most `c < 1` and
let the updates read each written value at most once per site. An observable `F` of the record that
moves by at most `d u` with the value written at `u` satisfies
`P(|F - E F| ≥ t) ≤ 2 exp(-2 t² (1 - c)² / ∑ d u ^ 2)` from every starting configuration. If every
`d u` vanishes, division by zero makes the right side `2` and the statement carries no
information. -/
theorem record_concentration (s : ℕ → I) (hs : ReadOnce s) {N : ℕ} (σ : SpinConfig I S)
    (F : (Fin N → S) → ℝ) (d : Fin N → ℝ) (hF : SiteOscillationBound F d) (t : ℝ) (ht : 0 ≤ t) :
    (recordLaw γ s N 0 σ).real {w | t ≤ |F w - ∫ w', F w' ∂recordLaw γ s N 0 σ|} ≤
      2 * Real.exp (-2 * t ^ 2 * (1 - c) ^ 2 / ∑ u, d u ^ 2) := by
  have : Nonempty (Fin N → S) := nonempty_of_isProbabilityMeasure (recordLaw γ s N 0 σ)
  set D : ℕ → ℝ := fun u ↦ if h : u < N then d ⟨u, h⟩ else 0
  have hD (u : Fin N) : D u = d u := dite_eq_left u.isLt
  have hD₀ (u : ℕ) : 0 ≤ D u := by
    by_cases h : u < N
    · exact (hD ⟨u, h⟩).symm ▸ hF.nonneg ⟨u, h⟩
    · exact (show D u = 0 from dite_eq_right h).ge
  have hsum := sum_sq_writeRange_le (influenceCoeff γ) (influenceCoeff_nonneg γ) c hc hc₁ hrow
    hcol s hs D hD₀ N
  simp only [hD] at hsum
  have h := two_sided_tail_of_exp_moment (recordLaw γ s N 0 σ)
    (fun w ↦ F w - ∫ w', F w' ∂recordLaw γ s N 0 σ) ((∑ u, d u ^ 2) / (1 - c) ^ 2)
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)) (fun a ↦ ?_) t ht
  · rwa [div_div_eq_mul_div] at h
  refine (record_exp_moment_le γ s D hD₀ a N 0 F (fun u ↦ ?_) σ).trans ?_
  · simpa only [zero_add, hD] using hF u
  · rw [zero_add, ← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range
      (fun u ↦ writeRange (influenceCoeff γ) s D N u ^ 2)]
    gcongr

end Concentration

/-! ## Time averages over sweeps -/

section Sweeps

variable {I S : Type*} [DecidableEq I] {n : ℕ} [NeZero n] (e : Fin n ≃ I)

/-- The average of `f` over the configurations at the ends of the sweeps `1, …, T`. The run starts
from `σ`, updates the sites in the fixed order `e` and draws the values `w`. -/
def sweepAverage (f : SpinConfig I S → ℝ) (σ : SpinConfig I S) {T : ℕ} (w : Fin (T * n) → S) : ℝ :=
  (∑ k ∈ Finset.range T, f (stateAt (sweepOrder e) 0 σ w ((k + 1) * n))) / T

omit [DecidableEq I] in
lemma sweepOrder_mul_add (k : ℕ) (i : Fin n) : sweepOrder e (k * n + i) = e i := by
  refine congrArg e (Fin.ext ?_)
  change (k * n + i) % n = i
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- At the end of sweep `k + 1` the spin at `e i` is the value drawn at update `k * n + i`. In
particular the starting configuration has been overwritten. -/
theorem stateAt_sweep (σ : SpinConfig I S) {T : ℕ} (w : Fin (T * n) → S) (k : ℕ) (i : Fin n)
    (h : k * n + i < T * n) :
    stateAt (sweepOrder e) 0 σ w ((k + 1) * n) (e i) = w ⟨k * n + i, h⟩ := by
  have hw := stateAt_write (sweepOrder e) 0 σ w (k * n + i) h ((k + 1) * n)
    (by have := i.isLt; rw [add_mul, one_mul]; omega) fun t h₁ h₂ he ↦ ?_
  · rwa [zero_add, sweepOrder_mul_add] at hw
  · rw [zero_add, zero_add, sweepOrder_mul_add] at he
    have hm : t % n = i := congrArg Fin.val (e.injective he)
    rw [add_mul, one_mul] at h₂
    have ht : t = k * n + (t - k * n) := by omega
    rw [ht, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hm
    omega

lemma sweepAverage_start (f : SpinConfig I S → ℝ) (σ τ : SpinConfig I S) {T : ℕ}
    (w : Fin (T * n) → S) : sweepAverage e f σ w = sweepAverage e f τ w := by
  unfold sweepAverage
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ congrArg f (funext fun x ↦ ?_)
  obtain ⟨i, rfl⟩ := e.surjective x
  have h : k * n + i < T * n := by
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt (Finset.mem_range.1 hk))
    rw [Nat.succ_mul] at this
    have := i.isLt
    omega
  rw [stateAt_sweep e σ w k i h, stateAt_sweep e τ w k i h]

/-- The value drawn at update `t` is seen in exactly one configuration at the end of a sweep, so it
moves the time average by at most `δ / T` for the site updated at `t`. -/
theorem sweepAverage_oscillation (f : SpinConfig I S → ℝ) (δ : I → ℝ)
    (hf : SiteOscillationBound f δ) (σ : SpinConfig I S) (T : ℕ) :
    SiteOscillationBound (sweepAverage e f σ (T := T)) fun t ↦ δ (sweepOrder e t) / T := by
  intro t w w' h
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have : Nonempty (SpinConfig I S) := ⟨σ⟩
  have hd := Nat.div_add_mod' (t : ℕ) n
  have hlt := Nat.mod_lt (t : ℕ) hn
  have hterm (k : ℕ) (hkT : k < T) : |f (stateAt (sweepOrder e) 0 σ w ((k + 1) * n)) -
      f (stateAt (sweepOrder e) 0 σ w' ((k + 1) * n))| ≤
      if (t : ℕ) / n = k then δ (sweepOrder e t) else 0 := by
    have hoff (x : I) (hx : ¬ ((t : ℕ) / n = k ∧ x = sweepOrder e t)) :
        stateAt (sweepOrder e) 0 σ w ((k + 1) * n) x =
          stateAt (sweepOrder e) 0 σ w' ((k + 1) * n) x := by
      refine stateAt_congr _ _ _ _ _ _ _ fun u hu huk hs hl ↦ h _ fun he ↦ ?_
      subst he
      rw [zero_add] at hs
      dsimp only at hd hlt hx
      have hle : u / n ≤ k := Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hn).2 huk)
      have hne : u / n < k := lt_of_le_of_ne hle fun he ↦ hx ⟨he, hs.symm⟩
      have h₁ := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hne)
      rw [Nat.succ_mul] at h₁
      rw [add_mul, one_mul] at huk hl
      have hT := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hkT)
      rw [Nat.succ_mul] at hT
      refine hl (u + n) (by omega) (by omega) (by omega) ?_
      rw [zero_add, ← hs]
      exact congrArg e (Fin.ext (Nat.add_mod_right u n))
    split_ifs with hk
    · exact hf (sweepOrder e t) _ _ fun x hx ↦ hoff x fun h ↦ hx h.2
    · rw [show stateAt (sweepOrder e) 0 σ w ((k + 1) * n) =
        stateAt (sweepOrder e) 0 σ w' ((k + 1) * n) from funext fun x ↦ hoff x fun h ↦ hk h.1,
        sub_self, abs_zero]
  unfold sweepAverage
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k hk ↦
    hterm k (Finset.mem_range.1 hk)).trans ?_)
  rw [Finset.sum_ite_eq]
  split_ifs
  exacts [le_rfl, hf.nonneg _]

variable [Fintype I]

omit [DecidableEq I] in
/-- Every site is updated once in each sweep. -/
lemma sum_sweepOrder (g : I → ℝ) (T : ℕ) :
    ∑ t : Fin (T * n), g (sweepOrder e t) = T * ∑ x, g x := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have h (k : Fin T) (i : Fin n) : g (sweepOrder e (finProdFinEquiv (k, i) : Fin (T * n))) =
      g (e i) := by
    rw [← sweepOrder_mul_add e k i]
    congr 2
    simp [finProdFinEquiv, mul_comm, add_comm]
  simp only [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, e.sum_comp]

variable [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] (γ : GibbsSpec I S)
  (c : ℝ) (hc : 0 ≤ c) (hc₁ : c < 1) (hrow : ∀ x, ∑ y, influenceCoeff γ x y ≤ c)
  (hcol : ∀ y, ∑ x, influenceCoeff γ x y ≤ c)
  (f : SpinConfig I S → ℝ) (δ : I → ℝ) (hf : SiteOscillationBound f δ)

include hc hc₁ hrow hcol hf in
/-- **Error bar for the time average of a heat-bath run.** Take `T` sweeps of the exact heat bath
in the fixed order `e` from any starting configuration `σ`, inside a Dobrushin window with row and
column sums at most `c < 1`. The average `F` of `f` over the ends of the sweeps satisfies
`P(|F - E F| ≥ t) ≤ 2 exp(-2 t² T (1 - c)² / ∑ δ i ^ 2)`. The mean `E F` is that of the run, not of
the Gibbs measure, see `sweepAverage_bias_le`. If every `δ i` vanishes or `T = 0`, the right side is
`2` and the statement carries no information. -/
theorem sweepAverage_concentration (σ : SpinConfig I S) (T : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (recordLaw γ (sweepOrder e) (T * n) 0 σ).real
        {w | t ≤ |sweepAverage e f σ w -
          ∫ w', sweepAverage e f σ w' ∂recordLaw γ (sweepOrder e) (T * n) 0 σ|} ≤
      2 * Real.exp (-2 * t ^ 2 * T * (1 - c) ^ 2 / ∑ i, δ i ^ 2) := by
  have h := record_concentration γ c hc hc₁ hrow hcol (sweepOrder e) (readOnce_sweepOrder e) σ
    (sweepAverage e f σ (T := T)) _ (sweepAverage_oscillation e f δ hf σ T) t ht
  have hs : ∑ u : Fin (T * n), (δ (sweepOrder e u) / T) ^ 2 = (∑ i, δ i ^ 2) / T := by
    rw [sum_sweepOrder e (fun x ↦ (δ x / T) ^ 2) T]
    simp only [div_pow]
    rw [← Finset.sum_div]
    rcases eq_or_ne (T : ℝ) 0 with h0 | h0
    · simp [h0]
    · field_simp
  rwa [hs, div_div_eq_mul_div, mul_right_comm] at h

/-! ### Start-up bias -/

omit [MeasurableSingletonClass S] [Fintype S] [MeasurableSpace S] in
/-- One start-up estimate for all sweeps. If a function moves by at most `a x` with the spin at `x`
at the end of each sweep, the sensitivities to the starting spins add up to at most
`(∑ a x) c / (1 - c)`. Only the row bound is used. -/
theorem sum_startSens_sweep_le (C : I → I → ℝ) (hC : ∀ x y, 0 ≤ C x y) (c : ℝ) (hc : 0 ≤ c)
    (hc₁ : c < 1) (hrow : ∀ x, ∑ y, C x y ≤ c) (a : I → ℝ) (ha : ∀ x, 0 ≤ a x) (T : ℕ) :
    ∑ x, startSens C (sweepOrder e) (fun t ↦ a (sweepOrder e t)) (T * n) 0 x ≤
      (∑ x, a x) * (c / (1 - c)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  set b := startSens C (sweepOrder e) fun t ↦ a (sweepOrder e t) with hb
  have hb₀ : ∀ N m x, 0 ≤ b N m x := startSens_nonneg C hC _ _ fun _ ↦ ha _
  set K := ∑ x, a x with hK
  set M := K * (c / (1 - c)) with hM
  have hM₀ : 0 ≤ M := mul_nonneg (Finset.sum_nonneg fun x _ ↦ ha x)
    (div_nonneg hc (by linarith))
  have hMK : c * (M + K) = M := by
    have : 1 - c ≠ 0 := by linarith
    rw [hM]; field_simp; ring
  -- sites still to be updated in the current sweep count with weight one, the others wait for `c`
  have key (N : ℕ) : ∀ m, (m + N) % n = 0 →
      ∑ x, (if m % n ≤ (e.symm x : ℕ) then b N m x else c * (b N m x + a x)) ≤ M := by
    induction N with
    | zero =>
      intro m hm
      rw [add_zero] at hm
      simpa [hm, hb, startSens] using hM₀
    | succ N ih =>
      intro m hm
      have hi := ih (m + 1) (by rw [← hm]; congr 1; omega)
      set y := sweepOrder e m with hy
      have hpos : (e.symm y : ℕ) = m % n := by rw [hy, sweepOrder, e.symm_apply_apply]; rfl
      set R := a y + b N (m + 1) y with hR
      have hR₀ : 0 ≤ R := add_nonneg (ha y) (hb₀ _ _ _)
      have hbs (x : I) : b (N + 1) m x = C y x * R + if x = y then 0 else b N (m + 1) x := rfl
      have hposne (x : I) (hx : x ≠ y) : (e.symm x : ℕ) ≠ m % n := fun h ↦
        hx (e.symm.injective (Fin.ext (h.trans hpos.symm)))
      -- one step backwards
      have hstep : ∑ x, (if m % n ≤ (e.symm x : ℕ) then b (N + 1) m x else
          c * (b (N + 1) m x + a x)) ≤ ∑ x, if x = y then c * R else
            if m % n ≤ (e.symm x : ℕ) then b N (m + 1) x else c * (b N (m + 1) x + a x) := by
        calc
          _ ≤ ∑ x, (C y x * R + if x = y then 0 else
              if m % n ≤ (e.symm x : ℕ) then b N (m + 1) x else c * (b N (m + 1) x + a x)) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [hbs]
            by_cases hx : x = y
            · rw [ite_eq_left (by rw [hx, hpos]), ite_eq_left hx, ite_eq_left hx]
            · simp only [ite_eq_right hx]
              split_ifs
              · exact le_rfl
              · have := mul_nonneg (hC y x) hR₀
                nlinarith
          _ ≤ c * R + ∑ x, (if x = y then 0 else
              if m % n ≤ (e.symm x : ℕ) then b N (m + 1) x else c * (b N (m + 1) x + a x)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
            exact add_le_add (mul_le_mul_of_nonneg_right (hrow y) hR₀) le_rfl
          _ = _ := by
            rw [← Finset.sum_ite_eq' Finset.univ y (fun _ ↦ c * R) |>.trans
              (ite_eq_left (Finset.mem_univ y)), ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            split_ifs <;> simp
      refine hstep.trans ?_
      by_cases hlast : m % n + 1 < n
      · refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_)) hi
        have hm1 : (m + 1) % n = m % n + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt hlast]
        rw [hm1]
        by_cases hx : x = y
        · rw [ite_eq_left hx, ite_eq_right (by rw [hx, hpos]; omega), hx, hR, add_comm (a y)]
        · have := hposne x hx
          rw [ite_eq_right hx]
          by_cases hle : m % n ≤ (e.symm x : ℕ)
          · rw [ite_eq_left hle, ite_eq_left (by omega)]
          · rw [ite_eq_right hle, ite_eq_right (by omega)]
      · have hlt := Nat.mod_lt m hn
        have hm1 : (m + 1) % n = 0 := by
          rw [← Nat.mod_add_mod, show m % n + 1 = n by omega, Nat.mod_self]
        simp only [hm1, Nat.zero_le, ite_true] at hi
        calc
          _ = ∑ x, c * (b N (m + 1) x + a x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hx : x = y
            · rw [ite_eq_left hx, hx, hR, add_comm (a y)]
            · have := hposne x hx
              have := (e.symm x).isLt
              rw [ite_eq_right hx, ite_eq_right (by omega)]
          _ = c * (∑ x, b N (m + 1) x + K) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
          _ ≤ c * (M + K) := by gcongr
          _ = M := hMK
  have h := key (T * n) 0 (by simp)
  simpa using h

variable (μ : Measure (SpinConfig I S)) [IsProbabilityMeasure μ] (hμ : IsGibbsMeasure γ μ)

include hμ in
/-- A single heat-bath update preserves the Gibbs measure. -/
lemma integral_siteLaw_update (i : I) (h : SpinConfig I S → ℝ) :
    ∫ σ, ∫ v, h (Function.update σ i v) ∂siteLaw γ i σ ∂μ = ∫ σ, h σ ∂μ := by
  have h₁ (σ : SpinConfig I S) : ∫ v, h (Function.update σ i v) ∂siteLaw γ i σ =
      ∑ τ, (γ.condDist {i} σ).real {τ} * h τ := by
    have hp : ∀ᵐ τ ∂γ.condDist {i} σ, ∀ x, x ∉ ({i} : Finset I) → τ x = σ x :=
      (mem_ae_iff_prob_eq_one (Set.toFinite _).measurableSet).2 (γ.proper {i} σ)
    rw [siteLaw, marginalAtSite, integral_map (measurable_pi_apply i).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
    have hu : (fun τ : SpinConfig I S ↦ h (Function.update σ i (τ i))) =ᵐ[γ.condDist {i} σ] h := by
      filter_upwards [hp] with τ hτ
      refine congrArg h (funext fun x ↦ ?_)
      by_cases hx : x = i
      · rw [hx, Function.update_self]
      · rw [Function.update_of_ne hx, hτ x (by simpa using hx)]
    rw [integral_congr_ae hu, integral_fintype Integrable.of_finite]
    rfl
  simp only [h₁]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [integral_mul_const, smul_eq_mul]
  congr 1
  exact (hμ.dlr {i} {τ} (measurableSet_singleton τ)).symm

include hμ in
/-- A run started from the Gibbs measure has the Gibbs law at every time. -/
theorem integral_stateAt_gibbs (s : ℕ → I) (N : ℕ) : ∀ m j : ℕ,
    ∫ σ, ∫ w, f (stateAt s m σ w j) ∂recordLaw γ s N m σ ∂μ = ∫ σ, f σ ∂μ := by
  induction N with
  | zero =>
    intro m j
    have h (σ : SpinConfig I S) (w : Fin 0 → S) : stateAt s m σ w j = σ := by
      induction j with
      | zero => rfl
      | succ j ih => rw [stateAt, dite_eq_right (Nat.not_lt_zero j), ih]
    simp [h]
  | succ N ih =>
    intro m j
    cases j with
    | zero => simp [stateAt]
    | succ j =>
      simp only [integral_recordLaw_succ, stateAt_cons]
      rw [integral_siteLaw_update γ μ hμ (s m) fun σ ↦
        ∫ w, f (stateAt s (m + 1) σ w j) ∂recordLaw γ s N (m + 1) σ]
      exact ih (m + 1) j

include hc hc₁ hrow hf hμ in
/-- **Start-up bias.** From any starting configuration the mean of the time average over `T` sweeps
differs from the Gibbs mean of `f` by at most `(∑ δ i) c / (T (1 - c))`. Only the row bound is
used. -/
theorem sweepAverage_bias_le (σ : SpinConfig I S) {T : ℕ} (hT : 0 < T) :
    |∫ w, sweepAverage e f σ w ∂recordLaw γ (sweepOrder e) (T * n) 0 σ - ∫ τ, f τ ∂μ| ≤
      (∑ i, δ i) * c / (T * (1 - c)) := by
  classical
  have : Nonempty (SpinConfig I S) := ⟨σ⟩
  have hT' : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
  have ha (x : I) : 0 ≤ δ x / T := div_nonneg (hf.nonneg x) (Nat.cast_nonneg _)
  set E : SpinConfig I S → ℝ := fun τ ↦
    ∫ w, sweepAverage e f σ w ∂recordLaw γ (sweepOrder e) (T * n) 0 τ with hE
  have hmean : ∫ τ, E τ ∂μ = ∫ τ, f τ ∂μ := by
    have hEτ (τ : SpinConfig I S) : E τ =
        (∑ k ∈ Finset.range T, ∫ w, f (stateAt (sweepOrder e) 0 τ w ((k + 1) * n))
          ∂recordLaw γ (sweepOrder e) (T * n) 0 τ) / T := by
      refine (integral_congr_ae (ae_of_all _ (sweepAverage_start e f σ τ))).trans ?_
      unfold sweepAverage
      rw [integral_div, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    simp only [hEτ]
    rw [integral_div, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    simp only [integral_stateAt_gibbs γ f μ hμ]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hT']
  have hosc (τ : SpinConfig I S) : |E σ - E τ| ≤ (∑ i, δ i) * c / (T * (1 - c)) := by
    refine (start_sensitivity γ (sweepOrder e) (fun t ↦ δ (sweepOrder e t) / T) (fun _ ↦ ha _)
      (T * n) 0 _ (by simpa only [zero_add] using sweepAverage_oscillation e f δ hf σ T)
      σ τ).trans ?_
    refine (Finset.sum_le_sum fun x _ ↦ ?_).trans ((sum_startSens_sweep_le e (influenceCoeff γ)
      (influenceCoeff_nonneg γ) c hc hc₁ hrow (fun x ↦ δ x / T) ha T).trans (le_of_eq ?_))
    · split_ifs
      exacts [startSens_nonneg _ (influenceCoeff_nonneg γ) _ _ (fun _ ↦ ha _) _ _ _, le_rfl]
    · rw [← Finset.sum_div, div_mul_div_comm]
  change |E σ - _| ≤ _
  rw [← hmean, show E σ - ∫ τ, E τ ∂μ = ∫ τ, (E σ - E τ) ∂μ by
    rw [integral_sub Integrable.of_finite Integrable.of_finite]; simp]
  refine abs_integral_le_integral_abs.trans ?_
  exact (integral_mono (g := fun _ ↦ (∑ i, δ i) * c / (T * (1 - c))) Integrable.of_finite
    Integrable.of_finite hosc).trans (le_of_eq (by simp))

include hc hc₁ hrow hcol hf hμ in
/-- **Error bar around the Gibbs mean.** The time average of `T` sweeps from any starting
configuration misses the Gibbs mean of `f` by `t` plus the start-up bias with probability at most
`2 exp(-2 t² T (1 - c)² / ∑ δ i ^ 2)`. If every `δ i` vanishes the right side is `2` and the
statement carries no information. -/
theorem sweepAverage_gibbs_error (σ : SpinConfig I S) {T : ℕ} (hT : 0 < T) (t : ℝ)
    (ht : 0 ≤ t) :
    (recordLaw γ (sweepOrder e) (T * n) 0 σ).real
        {w | t + (∑ i, δ i) * c / (T * (1 - c)) ≤ |sweepAverage e f σ w - ∫ τ, f τ ∂μ|} ≤
      2 * Real.exp (-2 * t ^ 2 * T * (1 - c) ^ 2 / ∑ i, δ i ^ 2) := by
  refine (measureReal_mono fun w hw ↦ ?_).trans
    (sweepAverage_concentration e γ c hc hc₁ hrow hcol f δ hf σ T t ht)
  have hb := sweepAverage_bias_le e γ c hc hc₁ hrow f δ hf μ hμ σ hT
  have hw : _ ≤ |sweepAverage e f σ w - ∫ τ, f τ ∂μ| := hw
  have := _root_.abs_sub_le (sweepAverage e f σ w)
    (∫ w', sweepAverage e f σ w' ∂recordLaw γ (sweepOrder e) (T * n) 0 σ) (∫ τ, f τ ∂μ)
  change t ≤ |_|
  linarith

end Sweeps

/-! ## The Ising model -/

section Ising

open TensorGibbs ClassicalIsing

/-- Turning one of `n` spins over moves the magnetization per site by at most `2 / n`. -/
lemma magnetization_oscillation {I : Type*} [Fintype I] (n : ℕ) :
    SiteOscillationBound (fun τ : I → Bool ↦ (∑ x, spin (τ x)) / n) fun _ ↦ 2 / n := by
  intro i τ τ' h
  dsimp only
  rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_eq_single i
    (fun x _ hx ↦ by rw [h x hx, sub_self]) (fun hi ↦ absurd (Finset.mem_univ _) hi), abs_div,
    Nat.abs_cast]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (Nat.cast_nonneg _)
  rw [abs_spin, abs_spin]
  norm_num

section Run

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n] (e : Fin n ≃ I)
  (G : SimpleGraph I) [DecidableRel G.Adj]

omit [DecidableEq I] in
include e in
private lemma sum_oscillation : ∑ _i : I, (2 : ℝ) / n = 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [Finset.sum_const, Finset.card_univ, ← Fintype.card_congr e, Fintype.card_fin, nsmul_eq_mul]
  field_simp

omit [DecidableEq I] in
include e in
private lemma sum_oscillation_sq : ∑ _i : I, ((2 : ℝ) / n) ^ 2 = 4 / n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [Finset.sum_const, Finset.card_univ, ← Fintype.card_congr e, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  norm_num

/-- **Magnetization of a heat-bath run of the Ising model.** The graph has degrees at most `Δ` and
the coupling satisfies `α = Δ tanh K < 1`. The magnetization per site, averaged over `T` sweeps in a
fixed order from any starting configuration, misses its Gibbs mean by `t + 2 α / (T (1 - α))` or
more with probability at most `2 exp(-t² T n (1 - α)² / 2)`, where `n` is the number of sites. The
influence bounds are `ising_influence_row` and `ising_influence_col`. -/
theorem ising_magnetization_error (Δ : ℕ) (hΔ : ∀ x, G.degree x ≤ Δ) (K : ℝ) (hK : 0 ≤ K)
    (hwin : Δ * Real.tanh K < 1) (σ : I → Bool) {T : ℕ} (hT : 0 < T) (t : ℝ) (ht : 0 ≤ t) :
    (recordLaw (tensorGibbsSpec G.Adj (isingWeight K)) (sweepOrder e) (T * n) 0 σ).real
        {w | t + 2 * (Δ * Real.tanh K) / (T * (1 - Δ * Real.tanh K)) ≤
          |sweepAverage e (fun τ ↦ (∑ x, spin (τ x)) / n) σ w -
            ∫ τ, (∑ x, spin (τ x)) / n ∂isingMeasure G K|} ≤
      2 * Real.exp (-t ^ 2 * T * n * (1 - Δ * Real.tanh K) ^ 2 / 2) := by
  have h := sweepAverage_gibbs_error e _ _
    (mul_nonneg (Nat.cast_nonneg _) (BeliefPropagation.Ising.tanh_nonneg hK)) hwin
    (ising_influence_row G hΔ hK) (ising_influence_col G hΔ hK) _ _ (magnetization_oscillation n)
    (isingMeasure G K) (gibbsMeasure_isGibbs G.Adj (isingWeight K)) σ hT t ht
  have h₂ : -2 * t ^ 2 * T * (1 - Δ * Real.tanh K) ^ 2 / (4 / n) =
      -t ^ 2 * T * n * (1 - Δ * Real.tanh K) ^ 2 / 2 := by
    rw [div_div_eq_mul_div]; ring
  rwa [sum_oscillation e, sum_oscillation_sq e, h₂] at h

/-- **Numbers for a run.** Take a graph with degrees at most four and `n ≥ 4096` sites, such as the
64 by 64 torus, a coupling `0 ≤ K ≤ 1/10` and `T ≥ 1000` sweeps in a fixed order from any starting
configuration. The mean of the time-averaged magnetization per site is within `1/750 < 0.0014` of
the Gibbs mean. The time average deviates from its own mean by `0.00224` or more with probability at
most `0.05`. The older window constant `isingAlpha 4 K` exceeds one at `K = 1/10`, see
`ising_window_four`. -/
theorem ising_magnetization_run_bounds (hn : 4096 ≤ n) (hG : ∀ x, G.degree x ≤ 4) {K : ℝ}
    (hK : 0 ≤ K) (hK' : K ≤ 1 / 10) (σ : I → Bool) {T : ℕ} (hT : 1000 ≤ T) :
    let P := recordLaw (tensorGibbsSpec G.Adj (isingWeight K)) (sweepOrder e) (T * n) 0 σ
    let F := sweepAverage e (fun τ ↦ (∑ x, spin (τ x)) / n) σ (T := T)
    |∫ w, F w ∂P - ∫ τ, (∑ x, spin (τ x)) / n ∂isingMeasure G K| ≤ 1 / 750 ∧
      P.real {w | 0.00224 ≤ |F w - ∫ w', F w' ∂P|} ≤ 0.05 := by
  intro P F
  have hα : ((4 : ℕ) : ℝ) * Real.tanh K ≤ 2 / 5 := by
    have := (le_abs_self _).trans (BeliefPropagation.Ising.abs_tanh_sub_tanh_le K 0)
    rw [Real.tanh_zero, sub_zero, sub_zero, abs_of_nonneg hK] at this
    push_cast
    linarith
  have hrow (x : I) := (ising_influence_row G hG hK x).trans hα
  have hcol (y : I) := (ising_influence_col G hG hK y).trans hα
  have hn' : (4096 : ℝ) ≤ n := by exact_mod_cast hn
  have hT' : (1000 : ℝ) ≤ T := by exact_mod_cast hT
  constructor
  · have h := sweepAverage_bias_le e _ (2 / 5) (by norm_num) (by norm_num) hrow _ _
      (magnetization_oscillation n) (isingMeasure G K)
      (gibbsMeasure_isGibbs G.Adj (isingWeight K)) σ (show 0 < T by omega)
    rw [sum_oscillation e] at h
    refine h.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · have h := sweepAverage_concentration e _ (2 / 5) (by norm_num) (by norm_num) hrow hcol _ _
      (magnetization_oscillation n) σ T 0.00224 (by norm_num)
    rw [sum_oscillation_sq e, div_div_eq_mul_div] at h
    refine h.trans ?_
    have hnT : (1000 : ℝ) * 4096 ≤ T * n := mul_le_mul hT' hn' (by norm_num) (by linarith)
    have hx : -2 * (0.00224 : ℝ) ^ 2 * T * (1 - 2 / 5) ^ 2 * n / 4 ≤ -(369 / 100) := by
      linarith
    have he : 40 ≤ Real.exp (369 / 100) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 14)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have h40 : Real.exp (-(369 / 100)) ≤ 1 / 40 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) he
    linarith [(Real.exp_le_exp.2 hx).trans h40]

/-- For the runs of `ising_magnetization_run_bounds` the time-averaged magnetization per site misses
the Gibbs mean by `0.0036` or more with probability at most `0.05`. -/
theorem ising_magnetization_run_gibbs (hn : 4096 ≤ n) (hG : ∀ x, G.degree x ≤ 4) {K : ℝ}
    (hK : 0 ≤ K) (hK' : K ≤ 1 / 10) (σ : I → Bool) {T : ℕ} (hT : 1000 ≤ T) :
    (recordLaw (tensorGibbsSpec G.Adj (isingWeight K)) (sweepOrder e) (T * n) 0 σ).real
        {w | 0.0036 ≤ |sweepAverage e (fun τ ↦ (∑ x, spin (τ x)) / n) σ w -
          ∫ τ, (∑ x, spin (τ x)) / n ∂isingMeasure G K|} ≤ 0.05 := by
  obtain ⟨hb, hd⟩ := ising_magnetization_run_bounds e G hn hG hK hK' σ hT
  refine (measureReal_mono fun w hw ↦ ?_).trans hd
  rw [Set.mem_ofPred_eq] at hw ⊢
  have := hw.trans (_root_.abs_sub_le _ (∫ w', sweepAverage e (fun τ ↦ (∑ x, spin (τ x)) / n) σ w'
    ∂recordLaw (tensorGibbsSpec G.Adj (isingWeight K)) (sweepOrder e) (T * n) 0 σ) _)
  norm_num at this hb ⊢
  linarith

end Run

/-- The 64 by 64 torus at `K = 1/10` meets the hypotheses of `ising_magnetization_run_gibbs`. -/
example [DecidableRel (SimpleGraph.cycleGraph 64 □ SimpleGraph.cycleGraph 64).Adj]
    (σ : Fin 64 × Fin 64 → Bool) {T : ℕ} (hT : 1000 ≤ T) :
    (recordLaw (tensorGibbsSpec (SimpleGraph.cycleGraph 64 □ SimpleGraph.cycleGraph 64).Adj
      (isingWeight (1 / 10))) (sweepOrder finProdFinEquiv.symm) (T * (64 * 64)) 0 σ).real
        {w | 0.0036 ≤ |sweepAverage finProdFinEquiv.symm
          (fun τ ↦ (∑ x, spin (τ x)) / (64 * 64 : ℕ)) σ w - ∫ τ, (∑ x, spin (τ x)) / (64 * 64 : ℕ)
            ∂isingMeasure (SimpleGraph.cycleGraph 64 □ SimpleGraph.cycleGraph 64) (1 / 10)|} ≤
      0.05 :=
  ising_magnetization_run_gibbs (n := 64 * 64) finProdFinEquiv.symm _ (by norm_num)
    (fun x ↦ by
      rw [SimpleGraph.degree_boxProd, SimpleGraph.cycleGraph_degree_three_le,
        SimpleGraph.cycleGraph_degree_three_le])
    (by norm_num) le_rfl σ hT

/-- For two coupled Ising spins the influence of one on the other is `tanh K`. It is positive at
every `K > 0`, so the error bars are not statements about independent spins only. -/
theorem ising_pair_influence_eq {K : ℝ} (hK : 0 ≤ K) :
    influenceCoeff (tensorGibbsSpec (⊤ : SimpleGraph (Fin 2)).Adj (isingWeight K)) 0 1 =
      Real.tanh K := by
  rw [ising_influence_eq _ hK (by simp)]
  simp

/-- `ising_magnetization_error` for two coupled spins, the complete graph on `Fin 2`. Here
`α = tanh K`, so the window is open at every `K ≥ 0`. -/
example (K : ℝ) (hK : 0 ≤ K) (σ : Fin 2 → Bool) {T : ℕ} (hT : 0 < T) (t : ℝ) (ht : 0 ≤ t) :
    (recordLaw (tensorGibbsSpec (⊤ : SimpleGraph (Fin 2)).Adj (isingWeight K))
      (sweepOrder (Equiv.refl (Fin 2))) (T * 2) 0 σ).real
        {w | t + 2 * Real.tanh K / (T * (1 - Real.tanh K)) ≤
          |sweepAverage (Equiv.refl (Fin 2)) (fun τ ↦ (∑ x, spin (τ x)) / (2 : ℕ)) σ w -
            ∫ τ : Fin 2 → Bool, (∑ x, spin (τ x)) / (2 : ℕ) ∂isingMeasure ⊤ K|} ≤
      2 * Real.exp (-t ^ 2 * T * (2 : ℕ) * (1 - Real.tanh K) ^ 2 / 2) := by
  have h := ising_magnetization_error (Equiv.refl (Fin 2)) ⊤ 1 (fun x ↦ by simp) K hK
    (by simpa using Real.tanh_lt_one K) σ hT t ht
  simpa only [Nat.cast_one, one_mul] using h

end Ising

end

end SKEFTHawking.MarkovSemigroups
