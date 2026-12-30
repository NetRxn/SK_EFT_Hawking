import Mathlib

/-!
# Stationary entrance windows of a finite reversible chain

The observed label is A on the left summand and B on the right. A raw window starts
at a fixed frame with B, then A, then another k frames of A. Its mass is computed
by the ordinary backward recursion, with no selection on the exit frame.

The compressed transition can have negative eigenvalues. Only I − K needs to be
positive semidefinite for this doubled-lag inequality. No geometric mixture or
physical drive inference follows. A detector with memory needs its own justification
of the joint reversible model.
-/

noncomputable section

namespace SKEFTHawking.ReversibleWindowCertificate

/-- Cauchy–Schwarz for a real symmetric form with possibly nontrivial null space. -/
theorem gram_sq_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : LinearMap.BilinForm ℝ V) (sym : ∀ x y, b x y = b y x)
    (psd : ∀ x, 0 ≤ b x x) (x y : V) : b x y ^ 2 ≤ b x x * b y y := by
  let : PreInnerProductSpace.Core ℝ V :=
    { inner := fun u v ↦ b u v
      conj_inner_symm := fun u v ↦ by simpa using sym v u
      re_inner_nonneg := fun u ↦ by simpa using psd u
      add_left := fun u v w ↦ by simp
      smul_left := fun u v r ↦ by simp }
  have h := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℝ) x y
  change ‖b x y‖ * ‖b y x‖ ≤ b x x * b y y at h
  rwa [sym y x, ← sq, Real.norm_eq_abs, sq_abs] at h

open Sum

/-- An unnormalized stationary measure suffices. Normalize it for probabilities. -/
structure Chain (A B : Type*) [Fintype A] [Fintype B] where
  ρ : A ⊕ B → ℝ
  P : A ⊕ B → A ⊕ B → ℝ
  weight : ∀ i, 0 ≤ ρ i
  prob : ∀ i j, 0 ≤ P i j
  row : ∀ i, ∑ j, P i j = 1
  balance : ∀ i j, ρ i * P i j = ρ j * P j i

namespace Chain

variable {A B : Type*} [Fintype A] [Fintype B] (C : Chain A B)

/-- Detailed balance and row sums give stationarity on the entire frame space. -/
theorem stationary (j : A ⊕ B) : ∑ i, C.ρ i * C.P i j = C.ρ j := by
  simp_rw [fun i ↦ C.balance i j]
  rw [← Finset.mul_sum, C.row, mul_one]

/-- Backward transition killed upon leaving A. -/
def K : Module.End ℝ (A → ℝ) where
  toFun f i := ∑ j, C.P (inl i) (inl j) * f j
  map_add' f g := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r f := by ext i; simp [Finset.mul_sum, mul_left_comm]

/-- Weighted pairing on A. -/
def pair : LinearMap.BilinForm ℝ (A → ℝ) :=
  LinearMap.mk₂ ℝ (fun f g ↦ ∑ i, C.ρ (inl i) * (f i * g i))
    (by intros; simp [add_mul, mul_add, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum, mul_assoc, mul_left_comm])
    (by intros; simp [mul_add, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum, mul_left_comm])

theorem pair_symm (f g : A → ℝ) : C.pair f g = C.pair g f := by
  simp only [pair, LinearMap.mk₂_apply, mul_comm]

theorem self_adjoint (f g : A → ℝ) : C.pair (C.K f) g = C.pair f (C.K g) := by
  simp only [pair, LinearMap.mk₂_apply, K, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  linear_combination (f i * g j) * C.balance (inl j) (inl i)

theorem row_le (i : A) : C.K 1 i ≤ 1 := by
  have h := C.row (inl i)
  rw [Fintype.sum_sum_type] at h
  change (∑ j : A, C.P (inl i) (inl j) * (1 : A → ℝ) j) ≤ 1
  simp only [Pi.one_apply, mul_one]
  exact le_trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ ↦ C.prob (inl i) (inr j))) h.le

theorem contraction (f : A → ℝ) : C.pair (C.K f) (C.K f) ≤ C.pair f f := by
  have hj (i : A) : (C.K f i) ^ 2 ≤ C.K (fun j ↦ f j ^ 2) i := by
    have hn : 0 ≤ C.K (fun j ↦ f j ^ 2) i :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (C.prob _ _) (sq_nonneg _)
    refine le_trans ?_ (mul_le_of_le_one_left hn (C.row_le i))
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro j _; simpa using C.prob (inl i) (inl j)
    · exact fun j _ ↦ mul_nonneg (C.prob _ _) (sq_nonneg _)
    · intro j _; simp only [Pi.one_apply]; exact le_of_eq (by ring)
  calc
    _ ≤ C.pair 1 (C.K (fun j ↦ f j ^ 2)) := by
      simp only [pair, LinearMap.mk₂_apply, Pi.one_apply, one_mul, ← sq]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hj i) (C.weight _)
    _ = C.pair (C.K 1) (fun j ↦ f j ^ 2) := (C.self_adjoint _ _).symm
    _ ≤ _ := by
      simp only [pair, LinearMap.mk₂_apply, ← sq]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (sq_nonneg _) (C.row_le i)) (C.weight _)

/-- Defect of the killed kernel. -/
def W : Module.End ℝ (A → ℝ) := 1 - C.K

theorem commute_pow (k : ℕ) : Commute C.W (C.K ^ k) :=
  (show Commute C.W C.K from (Commute.one_left _).sub_left (Commute.refl _)).pow_right k

theorem adjoint_pow (k : ℕ) (f g : A → ℝ) :
    C.pair ((C.K ^ k) f) g = C.pair f ((C.K ^ k) g) := by
  induction k generalizing f g with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, C.self_adjoint, ih,
      ← mul_apply_eq_comp, ← pow_succ, pow_succ']

theorem W_symm (f g : A → ℝ) : C.pair f (C.W g) = C.pair g (C.W f) := by
  simp only [W, LinearMap.sub_apply, one_apply_eq_self, map_sub]
  rw [C.pair_symm f g, ← C.self_adjoint, C.pair_symm (C.K f)]

theorem W_psd (f : A → ℝ) : 0 ≤ C.pair f (C.W f) := by
  have hn : 0 ≤ C.pair (f - C.K f) (f - C.K f) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (C.weight _) (mul_self_nonneg _)
  simp only [map_sub, LinearMap.sub_apply, C.self_adjoint f f] at hn
  rw [W, LinearMap.sub_apply, one_apply_eq_self, map_sub]
  linarith [C.contraction f]

/-- Stationary B to A flux into a specified state of A. -/
def entry (i : A) : ℝ := ∑ j : B, C.ρ (inr j) * C.P (inr j) (inl i)

/-- The entry density relative to the restricted stationary measure is W applied to one.
This identity still holds on states of weight zero. -/
theorem entry_eq (i : A) : C.entry i = C.ρ (inl i) * C.W 1 i := by
  have h := C.stationary (inl i)
  rw [Fintype.sum_sum_type] at h
  simp_rw [fun j : A ↦ C.balance (inl j) (inl i)] at h
  rw [← Finset.mul_sum] at h
  change C.entry i = C.ρ (inl i) * ((1 : A → ℝ) i - C.K 1 i)
  simp only [K, Pi.one_apply, LinearMap.coe_mk, AddHom.coe_mk, mul_one, mul_sub]
  unfold entry
  linarith

/-- Mass of B followed by k+1 copies of A, computed from incoming edges and
the k-step survival recursion. No conditioning on a positive flux is needed. -/
def raw (k : ℕ) : ℝ := ∑ i, C.entry i * (C.K ^ k) 1 i

theorem raw_eq (k : ℕ) : C.raw k = C.pair 1 (C.W ((C.K ^ k) 1)) := by
  rw [C.W_symm]
  simp only [raw, C.entry_eq, pair, LinearMap.mk₂_apply, mul_assoc, mul_comm, mul_left_comm]

/-- The killed transition preserves the pointwise order. -/
theorem K_mono : Monotone C.K := by
  intro f g h i
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h j) (C.prob _ _)

theorem raw_nonneg (k : ℕ) : 0 ≤ C.raw k := by
  have hk : (0 : A → ℝ) ≤ (C.K ^ k) 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      simpa only [map_zero] using C.K_mono ih
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (C.weight _) (C.prob _ _)) (hk i)

theorem raw_antitone : Antitone C.raw := by
  apply antitone_nat_of_succ_le
  intro k
  have hk : (C.K ^ (k + 1)) 1 ≤ (C.K ^ k) 1 := by
    induction k with
    | zero => simpa using (show C.K 1 ≤ 1 from C.row_le)
    | succ k ih =>
      conv_lhs => rw [pow_succ', mul_apply_eq_comp]
      conv_rhs => rw [pow_succ', mul_apply_eq_comp]
      exact C.K_mono ih
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hk i)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (C.weight _) (C.prob _ _))

/-- Splitting a window at any interior lag gives the Gram kernel for the W form. -/
theorem raw_add (k l : ℕ) :
    C.raw (k + l) = C.pair ((C.K ^ k) 1) (C.W ((C.K ^ l) 1)) := by
  rw [C.raw_eq, pow_add, ← mul_apply_eq_comp C.W, ← mul_assoc,
    (C.commute_pow k).eq, mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp, C.adjoint_pow]

/-- E, F and G correspond to zero, k and 2k extra frames of A. -/
theorem raw_window (k : ℕ) : C.raw k ^ 2 ≤ C.raw 0 * C.raw (2 * k) := by
  rw [two_mul, C.raw_add k k, C.raw_eq k, C.raw_eq 0, pow_zero, one_apply_eq_self]
  exact gram_sq_le (C.pair.compRight C.W) C.W_symm C.W_psd _ _

theorem zero_flux (h : C.raw 0 = 0) (k : ℕ) : C.raw k = 0 := by
  have hw := C.raw_window k
  rw [h, zero_mul] at hw
  exact sq_eq_zero_iff.mp (le_antisymm hw (sq_nonneg _))

/-- Direct interval check for preselected windows. The caller must supply simultaneous
bounds on the ideal masses, including any correction for whole-window calibration. -/
theorem window_bounds (k : ℕ) {uE lF uG : ℝ}
    (he : C.raw 0 ≤ uE) (hf : lF ≤ C.raw k) (hg : C.raw (2 * k) ≤ uG) :
    max 0 lF ^ 2 ≤ uE * uG :=
  calc
    _ ≤ C.raw k ^ 2 := pow_le_pow_left₀ (le_max_left _ _) (max_le (C.raw_nonneg k) hf) 2
    _ ≤ _ := (C.raw_window k).trans (mul_le_mul he hg (C.raw_nonneg _) ((C.raw_nonneg 0).trans he))

/-- Survival given a stationary entrance, used only with positive entrance mass. -/
def survival (k : ℕ) : ℝ := C.raw k / C.raw 0

theorem survival_sq_le (h : 0 < C.raw 0) (k : ℕ) :
    C.survival k ^ 2 ≤ C.survival (2 * k) := by
  unfold survival
  field_simp
  nlinarith [C.raw_window k]

/-- For two independent runs with the same stationary entry law in one fixed stratum,
the plus event (short, long) dominates the minus event (nonshort, intermediate).
The products encode independence. This gives no independence of successive runs. -/
theorem sign_pair (h : 0 < C.raw 0) (k : ℕ) :
    C.survival k * (C.survival k - C.survival (2 * k)) ≤
      (1 - C.survival k) * C.survival (2 * k) := by
  nlinarith [C.survival_sq_le h k]

end Chain
end SKEFTHawking.ReversibleWindowCertificate
