import Mathlib

/-!
# Slow exit from a set of states of a stationary finite Markov process

A finite state space, a generator `Q` (off-diagonal rates nonnegative, rows adding up
to zero) and a stationary law `π`. The process starts from `π` conditioned on a set `G`.

* `survival Q π G t` is the probability of not having left `G` up to time `t`, written
  with the exponential of the generator killed outside `G`, so that no measure on paths
  is needed.
* `one_sub_flux_le_survival`: it is at least `1 - t · flux / π(G)`, where the flux
  `∑_{x ∈ G, y ∉ G} π x · Q x y` is the stationary rate of exits. The bound has the
  exact slope at `t = 0` (`hasDerivAt_survival_zero`).
* `flux_le_of_balance`: if exits from `G` land in `B` and detailed balance holds, the
  flux is at most `R · π(B)`, with `R` a bound on the total rate from a state of `B`
  into `G`.
* `survival_le_sum_law`: a readout that is constant on `G` keeps its value at time `t`
  with probability at least `survival Q π G t`, in the full (not killed) process.
* `wrong_readout_le`: the three together.
* `one_sub_flux_le_stepSurvival`: the same bound for a stochastic matrix and `n` steps.

The start is thermal within the sector `G`, not a perfect state. The argument is the
standard one for passive memories, see Dennis, Kitaev, Landahl and Preskill,
J. Math. Phys. 43, 4452 (2002); Alicki, Horodecki, Horodecki and Horodecki, Open Syst.
Inf. Dyn. 17, 1 (2010); Chesi, Loss, Bravyi and Terhal, New J. Phys. 12, 025013 (2010).
Nothing here is claimed as new.
-/

noncomputable section

namespace SKEFTHawking.ReversibleExit

open Finset Matrix

/-! ### Exponentials of matrices with nonnegative off-diagonal entries -/

section Exp

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Operator in
/-- The exponential series of a real matrix, entry by entry. -/
theorem hasSum_exp_apply (A : Matrix n n ℝ) (i j : n) :
    HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (A ^ k) i j) (NormedSpace.exp A i j) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  exact (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).hasSum h

open scoped Matrix.Norms.Operator in
/-- Adding a multiple of the identity multiplies the exponential by a number. -/
theorem exp_eq_smul_exp_shift (A : Matrix n n ℝ) (c : ℝ) :
    NormedSpace.exp A = Real.exp (-c) • NormedSpace.exp (A + c • (1 : Matrix n n ℝ)) := by
  have h1 : A = (A + c • (1 : Matrix n n ℝ)) + algebraMap ℝ (Matrix n n ℝ) (-c) := by
    rw [Algebra.algebraMap_eq_smul_one, neg_smul, add_neg_cancel_right]
  conv_lhs => rw [h1]
  have h2 := NormedSpace.exp_add_of_commute
    (Algebra.commute_algebraMap_right (-c) (A + c • (1 : Matrix n n ℝ)))
  refine h2.trans ?_
  rw [← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, mul_one]
  rfl

/-- Powers of an entrywise nonnegative matrix are entrywise nonnegative. -/
theorem pow_apply_nonneg {A : Matrix n n ℝ} (h : ∀ i j, 0 ≤ A i j) (k : ℕ) (i j : n) :
    0 ≤ (A ^ k) i j := by
  induction k generalizing j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun l _ => mul_nonneg (ih l) (h l j)

/-- A shift that makes every entry nonnegative. -/
private theorem exists_shift {A : Matrix n n ℝ} (h : ∀ i j, i ≠ j → 0 ≤ A i j) :
    ∃ c : ℝ, ∀ i j, 0 ≤ (A + c • (1 : Matrix n n ℝ)) i j := by
  refine ⟨∑ i, |A i i|, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    have h1 := single_le_sum (f := fun i => |A i i|) (fun i _ => abs_nonneg _) (mem_univ i)
    have h2 := neg_abs_le (A i i)
    simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
    linarith
  · simpa [one_apply_ne hij] using h i j hij

/-- The exponential of a matrix with nonnegative off-diagonal entries is entrywise
nonnegative. -/
theorem exp_apply_nonneg {A : Matrix n n ℝ} (h : ∀ i j, i ≠ j → 0 ≤ A i j) (i j : n) :
    0 ≤ NormedSpace.exp A i j := by
  obtain ⟨c, hc⟩ := exists_shift h
  rw [exp_eq_smul_exp_shift A c, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le ((hasSum_exp_apply _ i j).nonneg fun k =>
    mul_nonneg (by positivity) (pow_apply_nonneg hc k i j))

/-- A principal submatrix of a nonnegative matrix has smaller powers. -/
private theorem submatrix_pow_le {A : Matrix n n ℝ} (h : ∀ i j, 0 ≤ A i j) (G : Finset n)
    (k : ℕ) (x y : G) :
    ((A.submatrix (Subtype.val : G → n) Subtype.val) ^ k) x y ≤ (A ^ k) x y := by
  induction k generalizing y with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    calc _ ≤ ∑ l : G, (A ^ k) x l * A l y :=
          sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (ih l) (h l y)
      _ = ∑ l ∈ G, (A ^ k) x l * A l y := sum_coe_sort G fun l => (A ^ k) x l * A l y
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ G) fun l _ _ =>
          mul_nonneg (pow_apply_nonneg h k _ _) (h l y)

/-- Killing outside `G` lowers the exponential on `G`. -/
theorem exp_submatrix_le {A : Matrix n n ℝ} (h : ∀ i j, i ≠ j → 0 ≤ A i j) (G : Finset n)
    (x y : G) :
    NormedSpace.exp (A.submatrix (Subtype.val : G → n) Subtype.val) x y ≤
      NormedSpace.exp A x y := by
  obtain ⟨c, hc⟩ := exists_shift h
  have hs : A.submatrix (Subtype.val : G → n) Subtype.val + c • (1 : Matrix G G ℝ) =
      (A + c • (1 : Matrix n n ℝ)).submatrix Subtype.val Subtype.val := by
    ext a b
    simp [Matrix.one_apply]
  rw [exp_eq_smul_exp_shift A c, exp_eq_smul_exp_shift (A.submatrix _ _) c, hs,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hasSum_le (fun k => mul_le_mul_of_nonneg_left
    (submatrix_pow_le hc G k x y) (by positivity)) (hasSum_exp_apply _ x y)
    (hasSum_exp_apply _ _ _)) (Real.exp_pos _).le

/-- A matrix element as a linear functional of the matrix. -/
private def pairing (w v : n → ℝ) : Matrix n n ℝ →ₗ[ℝ] ℝ where
  toFun M := w ⬝ᵥ (M *ᵥ v)
  map_add' M N := by rw [add_mulVec, dotProduct_add]
  map_smul' r M := by rw [smul_mulVec, dotProduct_smul]; rfl

open scoped Matrix.Norms.Operator in
/-- Derivative of a matrix element of `exp (t A)`, with `A` on the right. -/
theorem hasDerivAt_pair_right (A : Matrix n n ℝ) (w v : n → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => w ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ v))
      (w ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ (A *ᵥ v))) t := by
  have h := (LinearMap.toContinuousLinearMap (pairing w v)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) A t)
  rw [mulVec_mulVec]
  exact h

open scoped Matrix.Norms.Operator in
/-- Derivative of a matrix element of `exp (t A)`, with `A` on the left. -/
theorem hasDerivAt_pair_left (A : Matrix n n ℝ) (w v : n → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => w ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ v))
      ((w ᵥ* A) ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ v)) t := by
  have h := (LinearMap.toContinuousLinearMap (pairing w v)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t)
  rw [← dotProduct_mulVec, mulVec_mulVec]
  exact h

omit [Fintype n] [DecidableEq n] in
private theorem smul_offDiag {A : Matrix n n ℝ} (h : ∀ i j, i ≠ j → 0 ≤ A i j) {t : ℝ}
    (ht : 0 ≤ t) (i j : n) (hij : i ≠ j) : 0 ≤ (t • A) i j :=
  mul_nonneg ht (h i j hij)

private theorem exp_mulVec_nonneg {A : Matrix n n ℝ} (h : ∀ i j, i ≠ j → 0 ≤ A i j) {t : ℝ}
    (ht : 0 ≤ t) {v : n → ℝ} (hv : 0 ≤ v) : 0 ≤ NormedSpace.exp (t • A) *ᵥ v := fun i =>
  sum_nonneg fun j _ => mul_nonneg (exp_apply_nonneg (smul_offDiag h ht) i j) (hv j)

/-- If `w A ≤ 0`, the row vector `w exp (t A)` decreases in `t`. -/
theorem pair_exp_le {A : Matrix n n ℝ} (h : ∀ i j, i ≠ j → 0 ≤ A i j) {w v : n → ℝ}
    (hw : w ᵥ* A ≤ 0) (hv : 0 ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    w ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ v) ≤ w ⬝ᵥ v := by
  have hanti : AntitoneOn (fun t : ℝ => w ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ v)) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (hasDerivAt_pair_left A w v s).continuousAt.continuousWithinAt)
      (fun s _ => (hasDerivAt_pair_left A w v s).differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(hasDerivAt_pair_left A w v s).deriv]
    exact sum_nonpos fun i _ =>
      mul_nonpos_of_nonpos_of_nonneg (hw i) (exp_mulVec_nonneg h (le_of_lt hs) hv i)
  simpa using hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht

/-- If `w A ≤ 0` and `A 1 ≤ 0`, the total mass of `w exp (t A)` falls at most at the
initial rate. -/
theorem le_pair_exp_one {A : Matrix n n ℝ} (h : ∀ i j, i ≠ j → 0 ≤ A i j) {w : n → ℝ}
    (hw : w ᵥ* A ≤ 0) (hA : A *ᵥ 1 ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    w ⬝ᵥ 1 + t * (w ⬝ᵥ (A *ᵥ 1)) ≤ w ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ 1) := by
  have hd : ∀ s : ℝ, HasDerivAt
      (fun t : ℝ => w ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ 1) - t * (w ⬝ᵥ (A *ᵥ 1)))
      (w ⬝ᵥ (NormedSpace.exp (s • A) *ᵥ (A *ᵥ 1)) - w ⬝ᵥ (A *ᵥ 1)) s := fun s => by
    have h1 := (hasDerivAt_pair_right A w 1 s).sub
      ((hasDerivAt_id s).mul_const (w ⬝ᵥ (A *ᵥ 1)))
    rw [one_mul] at h1
    exact h1
  have hmono : MonotoneOn
      (fun t : ℝ => w ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ 1) - t * (w ⬝ᵥ (A *ᵥ 1))) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(hd s).deriv]
    have h1 := pair_exp_le h hw (v := -(A *ᵥ 1)) (by simpa using hA) (le_of_lt hs)
    rw [mulVec_neg, dotProduct_neg, dotProduct_neg] at h1
    linarith
  have h2 := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp only [zero_smul, NormedSpace.exp_zero, one_mulVec, zero_mul, sub_zero] at h2
  linarith

/-- If the rows of `A` add up to zero, those of `exp (t A)` add up to one. -/
theorem exp_mulVec_one {A : Matrix n n ℝ} (hA : A *ᵥ 1 = 0) (t : ℝ) :
    NormedSpace.exp (t • A) *ᵥ 1 = 1 := by
  funext i
  have hd : ∀ s : ℝ, HasDerivAt
      (fun t : ℝ => Pi.single i 1 ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ 1)) 0 s := fun s => by
    simpa [hA] using hasDerivAt_pair_right A (Pi.single i 1) 1 s
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simpa using h

end Exp

/-! ### Continuous time -/

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A generator of a Markov process: nonnegative rates, rows adding up to zero. -/
structure IsGenerator (Q : Matrix S S ℝ) : Prop where
  /-- The rates between distinct states are nonnegative. -/
  rate_nonneg : ∀ x y, x ≠ y → 0 ≤ Q x y
  /-- Every row adds up to zero. -/
  row_sum : ∀ x, ∑ y, Q x y = 0

/-- The matrix restricted to `G`: transitions out of `G` are lost. -/
def killed (Q : Matrix S S ℝ) (G : Finset S) : Matrix G G ℝ :=
  Q.submatrix Subtype.val Subtype.val

/-- The stationary rate of exits from `G`. -/
def flux (Q : Matrix S S ℝ) (π : S → ℝ) (G : Finset S) : ℝ :=
  ∑ x ∈ G, ∑ y ∈ Gᶜ, π x * Q x y

/-- Probability of never having left `G` up to time `t`, for the process started from
`π` conditioned on `G`: the total mass of `π_G exp (t Q_G)` over `π(G)`. -/
def survival (Q : Matrix S S ℝ) (π : S → ℝ) (G : Finset S) (t : ℝ) : ℝ :=
  ((fun x : G => π x) ⬝ᵥ (NormedSpace.exp (t • killed Q G) *ᵥ 1)) / ∑ x ∈ G, π x

/-- Probability of the state `y` at time `t`, for the full process started from `π`
conditioned on `G`. -/
def law (Q : Matrix S S ℝ) (π : S → ℝ) (G : Finset S) (t : ℝ) (y : S) : ℝ :=
  (∑ x ∈ G, π x * NormedSpace.exp (t • Q) x y) / ∑ x ∈ G, π x

omit [Fintype S] [DecidableEq S] in
private theorem pair_one (π : S → ℝ) (G : Finset S) :
    (fun x : G => π x) ⬝ᵥ 1 = ∑ x ∈ G, π x := by
  rw [dotProduct_one]; exact sum_coe_sort G π

omit [Fintype S] [DecidableEq S] in
private theorem killed_offDiag {Q : Matrix S S ℝ} (h : ∀ x y, x ≠ y → 0 ≤ Q x y)
    (G : Finset S) (x y : G) (hxy : x ≠ y) : 0 ≤ killed Q G x y :=
  h x y fun e => hxy (Subtype.ext e)

omit [Fintype S] [DecidableEq S] in
private theorem killed_mulVec_one (Q : Matrix S S ℝ) (G : Finset S) (x : G) :
    (killed Q G *ᵥ 1) x = ∑ y ∈ G, Q x y := by
  rw [mulVec, dotProduct_one]; exact sum_coe_sort G fun y => Q x y

omit [Fintype S] [DecidableEq S] in
private theorem vecMul_killed (Q : Matrix S S ℝ) (π : S → ℝ) (G : Finset S) (y : G) :
    ((fun x : G => π x) ᵥ* killed Q G) y = ∑ x ∈ G, π x * Q x y :=
  sum_coe_sort G fun x => π x * Q x y

private theorem killed_row_nonpos {Q : Matrix S S ℝ} (hQ : IsGenerator Q) (G : Finset S) :
    killed Q G *ᵥ 1 ≤ 0 := fun x => by
  rw [killed_mulVec_one, Pi.zero_apply]
  have h1 := hQ.row_sum x
  rw [← sum_add_sum_compl G] at h1
  have h2 : 0 ≤ ∑ y ∈ Gᶜ, Q x y := sum_nonneg fun y hy =>
    hQ.rate_nonneg _ _ fun e => mem_compl.1 hy (e ▸ x.2)
  linarith

private theorem vecMul_killed_nonpos {Q : Matrix S S ℝ} (hQ : IsGenerator Q) {π : S → ℝ}
    (hπ : 0 ≤ π) (hstat : π ᵥ* Q = 0) (G : Finset S) :
    (fun x : G => π x) ᵥ* killed Q G ≤ 0 := fun y => by
  rw [vecMul_killed, Pi.zero_apply]
  have h1 : ∑ x, π x * Q x y = 0 := congrFun hstat y
  rw [← sum_add_sum_compl G] at h1
  have h2 : 0 ≤ ∑ x ∈ Gᶜ, π x * Q x y := sum_nonneg fun x hx =>
    mul_nonneg (hπ x) (hQ.rate_nonneg _ _ fun e => mem_compl.1 hx (e ▸ y.2))
  linarith

private theorem pair_killed_one {Q : Matrix S S ℝ} (hQ : ∀ x, ∑ y, Q x y = 0) (π : S → ℝ)
    (G : Finset S) : (fun x : G => π x) ⬝ᵥ (killed Q G *ᵥ 1) = -flux Q π G := by
  have h1 : (fun x : G => π x) ⬝ᵥ (killed Q G *ᵥ 1) = ∑ x ∈ G, π x * ∑ y ∈ G, Q x y := by
    rw [← sum_coe_sort G fun x => π x * ∑ y ∈ G, Q x y]
    exact sum_congr rfl fun x _ => by rw [killed_mulVec_one]
  rw [h1, flux, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  have h2 := hQ x
  rw [← sum_add_sum_compl G] at h2
  rw [← mul_sum, ← mul_neg]
  congr 1
  linarith

omit [Fintype S] in
/-- At time zero nothing has left. -/
theorem survival_zero (Q : Matrix S S ℝ) {π : S → ℝ} {G : Finset S}
    (hG : 0 < ∑ x ∈ G, π x) : survival Q π G 0 = 1 := by
  rw [survival, zero_smul, NormedSpace.exp_zero, one_mulVec, pair_one, div_self hG.ne']

/-- The probability of not having left decreases with time. Stationarity is not used. -/
theorem survival_antitoneOn {Q : Matrix S S ℝ} (hQ : IsGenerator Q) {π : S → ℝ} (hπ : 0 ≤ π)
    (G : Finset S) : AntitoneOn (survival Q π G) (Set.Ici 0) := by
  have hd := hasDerivAt_pair_right (killed Q G) (fun x : G => π x) 1
  have h : AntitoneOn (fun t : ℝ => (fun x : G => π x) ⬝ᵥ
      (NormedSpace.exp (t • killed Q G) *ᵥ 1)) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(hd s).deriv]
    have h1 := exp_mulVec_nonneg (killed_offDiag hQ.rate_nonneg G) (le_of_lt hs)
      (v := -(killed Q G *ᵥ 1)) (by simpa using killed_row_nonpos hQ G)
    refine sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hπ i) ?_
    have h2 := h1 i
    rw [mulVec_neg] at h2
    simpa using h2
  exact fun s hs t ht hst => div_le_div_of_nonneg_right (h hs ht hst) (sum_nonneg fun x _ => hπ x)

/-- **Slow exit.** Started from the stationary law conditioned on `G`, the process has
not left `G` up to time `t` with probability at least `1 - t · flux / π(G)`. -/
theorem one_sub_flux_le_survival {Q : Matrix S S ℝ} (hQ : IsGenerator Q) {π : S → ℝ}
    (hπ : 0 ≤ π) (hstat : π ᵥ* Q = 0) {G : Finset S} (hG : 0 < ∑ x ∈ G, π x) {t : ℝ}
    (ht : 0 ≤ t) : 1 - t * (flux Q π G / ∑ x ∈ G, π x) ≤ survival Q π G t := by
  have h := le_pair_exp_one (killed_offDiag hQ.rate_nonneg G)
    (vecMul_killed_nonpos hQ hπ hstat G) (killed_row_nonpos hQ G) ht
  rw [pair_one, pair_killed_one hQ.row_sum] at h
  rw [survival, le_div_iff₀ hG, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hG.ne']
  linarith

/-- The slope of the survival probability at time zero is `-flux / π(G)`, so the linear
bound of `one_sub_flux_le_survival` cannot have a smaller constant. -/
theorem hasDerivAt_survival_zero {Q : Matrix S S ℝ} (hQ : ∀ x, ∑ y, Q x y = 0)
    (π : S → ℝ) (G : Finset S) :
    HasDerivAt (survival Q π G) (-(flux Q π G / ∑ x ∈ G, π x)) 0 := by
  have h := (hasDerivAt_pair_right (killed Q G) (fun x : G => π x) 1 0).div_const (∑ x ∈ G, π x)
  rwa [zero_smul, NormedSpace.exp_zero, one_mulVec, pair_killed_one hQ, neg_div] at h

/-- **Flux from detailed balance.** If every exit from `G` lands in `B` and each state of
`B` outside `G` has total rate at most `R` into `G`, the flux out of `G` is at most
`R · π(B)`. -/
theorem flux_le_of_balance {Q : Matrix S S ℝ} {π : S → ℝ} (hπ : 0 ≤ π)
    (hbal : ∀ x y, π x * Q x y = π y * Q y x) {G B : Finset S}
    (hexit : ∀ x ∈ G, ∀ y ∉ G, y ∉ B → Q x y = 0) {R : ℝ} (hR : 0 ≤ R)
    (hrate : ∀ y ∈ B, y ∉ G → ∑ x ∈ G, Q y x ≤ R) :
    flux Q π G ≤ R * ∑ y ∈ B, π y := by
  have hnn : ∀ y ∈ B, 0 ≤ R * π y := fun y _ => mul_nonneg hR (hπ y)
  calc flux Q π G = ∑ y ∈ Gᶜ, π y * ∑ x ∈ G, Q y x := by
        rw [flux, sum_comm]
        exact sum_congr rfl fun y _ => by
          rw [mul_sum]; exact sum_congr rfl fun x _ => hbal x y
    _ = ∑ y ∈ Gᶜ ∩ B, π y * ∑ x ∈ G, Q y x := by
        refine (sum_subset inter_subset_left fun y hy hyB => ?_).symm
        have hyG := mem_compl.1 hy
        rw [mul_sum]
        refine sum_eq_zero fun x hx => ?_
        rw [← hbal x y, hexit x hx y hyG fun h => hyB (mem_inter.2 ⟨hy, h⟩), mul_zero]
    _ ≤ ∑ y ∈ Gᶜ ∩ B, R * π y := sum_le_sum fun y hy => by
        rw [mul_comm R]
        exact mul_le_mul_of_nonneg_left
          (hrate y (mem_inter.1 hy).2 (mem_compl.1 (mem_inter.1 hy).1)) (hπ y)
    _ ≤ ∑ y ∈ B, R * π y := sum_le_sum_of_subset_of_nonneg inter_subset_right fun y hy _ =>
        hnn y hy
    _ = _ := (mul_sum _ _ _).symm

omit [DecidableEq S] in
/-- Detailed balance and zero row sums give stationarity. -/
theorem stationary_of_balance {Q : Matrix S S ℝ} (hQ : ∀ x, ∑ y, Q x y = 0) {π : S → ℝ}
    (hbal : ∀ x y, π x * Q x y = π y * Q y x) : π ᵥ* Q = 0 := by
  funext y
  change ∑ x, π x * Q x y = 0
  simp_rw [fun x => hbal x y, ← mul_sum, hQ, mul_zero]

/-- The law at time `t` has total mass one. -/
theorem sum_law {Q : Matrix S S ℝ} (hQ : ∀ x, ∑ y, Q x y = 0) {π : S → ℝ} {G : Finset S}
    (hG : 0 < ∑ x ∈ G, π x) (t : ℝ) : ∑ y, law Q π G t y = 1 := by
  have h1 : Q *ᵥ 1 = 0 := by
    funext x; rw [mulVec, dotProduct_one]; exact hQ x
  have h2 : ∀ x, ∑ y, NormedSpace.exp (t • Q) x y = 1 := fun x => by
    have := congrFun (exp_mulVec_one h1 t) x
    rwa [mulVec, dotProduct_one] at this
  simp only [law]
  rw [← sum_div, sum_comm]
  simp_rw [← mul_sum, h2, mul_one]
  exact div_self hG.ne'

/-- The law at time `t` has nonnegative weights. -/
theorem law_nonneg {Q : Matrix S S ℝ} (hQ : ∀ x y, x ≠ y → 0 ≤ Q x y) {π : S → ℝ} (hπ : 0 ≤ π)
    (G : Finset S) {t : ℝ} (ht : 0 ≤ t) (y : S) : 0 ≤ law Q π G t y :=
  div_nonneg (sum_nonneg fun x _ => mul_nonneg (hπ x)
    (exp_apply_nonneg (smul_offDiag hQ ht) x y)) (sum_nonneg fun x _ => hπ x)

/-- **Readout.** If `D` has the value `d` on `G`, then at time `t` it has the value `d`
with probability at least `survival Q π G t`. -/
theorem survival_le_sum_law {β : Type*} [DecidableEq β] {Q : Matrix S S ℝ}
    (hQ : ∀ x y, x ≠ y → 0 ≤ Q x y) {π : S → ℝ} (hπ : 0 ≤ π) {G : Finset S} {D : S → β} {d : β}
    (hD : ∀ x ∈ G, D x = d) {t : ℝ} (ht : 0 ≤ t) :
    survival Q π G t ≤ ∑ y with D y = d, law Q π G t y := by
  have hsub : G ⊆ univ.filter fun y => D y = d := fun x hx => by simpa using hD x hx
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => law_nonneg hQ hπ G ht y)
  simp only [law]
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (sum_nonneg fun x _ => hπ x)
  rw [sum_comm, ← sum_coe_sort G fun x => ∑ y ∈ G, π x * NormedSpace.exp (t • Q) x y]
  refine sum_le_sum fun x _ => ?_
  rw [mulVec, dotProduct_one, ← mul_sum, ← sum_coe_sort G fun y => NormedSpace.exp (t • Q) x y]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun y _ => exp_submatrix_le (smul_offDiag hQ ht) G x y) (hπ x)

/-- **Slow loss of a readout.** Let the rates satisfy detailed balance, let the readout
`D` have the value `d` on `G`, let exits from `G` land in `B`, and let `R` bound the
total rate into `G` from a state of `B` outside `G`. Started from the stationary law
conditioned on `G`, the readout at time `t` differs from `d` with probability at most
`t · R · π(B) / π(G)`. -/
theorem wrong_readout_le {β : Type*} [DecidableEq β] {Q : Matrix S S ℝ} (hQ : IsGenerator Q)
    {π : S → ℝ} (hπ : 0 ≤ π) (hbal : ∀ x y, π x * Q x y = π y * Q y x) {G B : Finset S}
    (hG : 0 < ∑ x ∈ G, π x) (hexit : ∀ x ∈ G, ∀ y ∉ G, y ∉ B → Q x y = 0) {R : ℝ} (hR : 0 ≤ R)
    (hrate : ∀ y ∈ B, y ∉ G → ∑ x ∈ G, Q y x ≤ R) {D : S → β} {d : β} (hD : ∀ x ∈ G, D x = d)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ y with D y ≠ d, law Q π G t y ≤ t * (R * ∑ y ∈ B, π y) / ∑ x ∈ G, π x := by
  have h1 := sum_filter_add_sum_filter_not univ (fun y => D y = d) (law Q π G t)
  rw [sum_law hQ.row_sum hG t] at h1
  have h2 := survival_le_sum_law hQ.rate_nonneg hπ hD ht
  have h3 := one_sub_flux_le_survival hQ hπ (stationary_of_balance hQ.row_sum hbal) hG ht
  have h4 := flux_le_of_balance hπ hbal hexit hR hrate
  have h5 : t * (flux Q π G / ∑ x ∈ G, π x) ≤ t * (R * ∑ y ∈ B, π y) / ∑ x ∈ G, π x := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 ht) hG.le
  linarith

/-! ### Discrete time -/

/-- Probability that `n` steps of the chain `P`, started from `π` conditioned on `G`,
all stay in `G`. -/
def stepSurvival (P : Matrix S S ℝ) (π : S → ℝ) (G : Finset S) (n : ℕ) : ℝ :=
  ((fun x : G => π x) ⬝ᵥ ((killed P G ^ n) *ᵥ 1)) / ∑ x ∈ G, π x

/-- **Slow exit in discrete time.** For a stochastic matrix with stationary law `π`, all
of the first `n` steps stay in `G` with probability at least `1 - n · flux / π(G)`. -/
theorem one_sub_flux_le_stepSurvival {P : Matrix S S ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (hrow : ∀ x, ∑ y, P x y = 1) {π : S → ℝ} (hπ : 0 ≤ π) (hstat : π ᵥ* P = π) {G : Finset S}
    (hG : 0 < ∑ x ∈ G, π x) (n : ℕ) :
    1 - n * (flux P π G / ∑ x ∈ G, π x) ≤ stepSurvival P π G n := by
  set w : G → ℝ := fun x => π x with hw
  have hwA : w ᵥ* killed P G ≤ w := fun y => by
    rw [hw, vecMul_killed]
    have h1 : ∑ x, π x * P x y = π y := congrFun hstat y
    change _ ≤ π y
    rw [← h1]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ G) fun x _ _ =>
      mul_nonneg (hπ x) (hP x y)
  have hle : ∀ n : ℕ, w ᵥ* killed P G ^ n ≤ w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← vecMul_vecMul]
      refine le_trans (fun y => ?_) hwA
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (ih x) (hP x y)
  -- the loss in one step
  have hout : ∀ x : G, (killed P G *ᵥ 1) x = 1 - ∑ y ∈ Gᶜ, P x y := fun x => by
    have h1 := hrow x
    rw [← sum_add_sum_compl G] at h1
    rw [killed_mulVec_one]; linarith
  have hflux : w ⬝ᵥ (fun x : G => ∑ y ∈ Gᶜ, P x y) = flux P π G := by
    simp only [flux, ← mul_sum]
    exact sum_coe_sort G fun x => π x * ∑ y ∈ Gᶜ, P x y
  have key : ∀ n : ℕ, ∑ x ∈ G, π x - n * flux P π G ≤ w ⬝ᵥ ((killed P G ^ n) *ᵥ 1) := by
    intro n
    induction n with
    | zero => simp [hw, pair_one]
    | succ n ih =>
      have h1 : killed P G *ᵥ 1 = 1 - fun x : G => ∑ y ∈ Gᶜ, P x y := funext hout
      have h2 : (w ᵥ* killed P G ^ n) ⬝ᵥ (fun x : G => ∑ y ∈ Gᶜ, P x y) ≤ flux P π G := by
        rw [← hflux]
        exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hle n x)
          (sum_nonneg fun y _ => hP x y)
      rw [pow_succ, ← mulVec_mulVec, h1, mulVec_sub, dotProduct_sub,
        dotProduct_mulVec w _ (fun x : G => ∑ y ∈ Gᶜ, P x y)]
      push_cast
      linarith
  rw [stepSurvival, le_div_iff₀ hG, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hG.ne']
  exact key n

/-! ### Two wells -/

/-- Two wells `0` and `2` behind a barrier state `1`: rate `1/100` from a well to the
barrier and rate `1` from the barrier to each well. -/
def twoWell : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(1 / 100), 1 / 100, 0; 1, -2, 1; 0, 1 / 100, -(1 / 100)]

/-- The stationary law of `twoWell`. -/
def twoWellLaw : Fin 3 → ℝ := ![100 / 201, 1 / 201, 100 / 201]

/-- **Two wells.** Started in the well `0`, the chain `twoWell` is found outside it at
time `t` with probability at most `t / 100`. This is `wrong_readout_le` with `G = {0}`,
`B = {1}` and `R = 1`. -/
theorem twoWell_wrong_le {t : ℝ} (ht : 0 ≤ t) :
    ∑ y with decide (y = 0) ≠ true, law twoWell twoWellLaw {0} t y ≤ t / 100 := by
  have hQ : IsGenerator twoWell := by
    constructor
    · intro x y; fin_cases x <;> fin_cases y <;> simp [twoWell]
    · intro x; fin_cases x <;> norm_num [twoWell, Fin.sum_univ_three]
  have h := wrong_readout_le hQ (π := twoWellLaw) (G := {0}) (B := {1}) (R := 1)
    (D := fun y => decide (y = 0)) (d := true)
    (by intro x; fin_cases x <;> simp [twoWellLaw] <;> norm_num)
    (by intro x y; fin_cases x <;> fin_cases y <;> norm_num [twoWellLaw, twoWell])
    (by simp [twoWellLaw])
    (by
      intro x hx y hy hy'
      rw [mem_singleton] at hx hy hy'
      subst hx
      fin_cases y <;> simp_all [twoWell])
    zero_le_one (by simp [twoWell]) (by simp) ht
  refine h.trans_eq ?_
  norm_num [twoWellLaw]
  ring

end SKEFTHawking.ReversibleExit
