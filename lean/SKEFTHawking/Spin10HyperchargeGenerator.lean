import SKEFTHawking.Spin4Hypercharge
import SKEFTHawking.Spin4SourceCommutant

/-!
# The real generator of catalogue hypercharge

The five mode weights sum to zero, so their half-weight rotations lift to
`I • catalogueY` without a scalar offset. On the ten real axes, commutation
with this generator is equivalent to preserving the polarization and the
colour/weak split. For every permutation of the five mode pairs at least
one doubled turn fails this test.

On the even exterior space we compute one commutator entry for the original
ordering and the doubled left I turn. This module treats all permutations
on real axes. `Spin10ChargeCommutant` extends that result to the paired spinor action.
The calculation assumes the five-mode catalogue and makes no physical identification
of the source axes.
-/

namespace SKEFTHawking.Spin10.Exterior
open Complex ADW.Spin4VectorCarrier
noncomputable section

private theorem copyAxes_value (b : Bool) (i : Fin 4) :
    copyAxes b i = (i.castSucc, b) := rfl

/-! ## Lift to the even exterior space -/

/-- The product of the two Majoranas of one mode acts diagonally in the occupation basis. -/
theorem same_mode (i : Mode) (v : State) (s : Blade) :
    bivector (i, false) (i, true) v s = (if i ∈ s.val then -I else I) * v s := by
  have h (u : Occupation) : majorana (i, false) u s.val =
      (if i ∈ s.val then -I else I) * majorana (i, true) u s.val := by
    let a : ℂ := (-1 : ℂ) ^ (s.val.filter (· < i)).card
    let t := if i ∈ s.val then s.val.erase i else insert i s.val
    change a * 1 * u t = _ * (a * (if i ∈ s.val then I else -I) * u t)
    split <;> ring_nf <;> simp [I_sq]
  have hh := congrFun (bivector_restrict (i, false) (i, true) v) s.val
  have he (w : State) : extendEven w s.val = w s := by simp [extendEven, s.property]
  rw [he, Module.End.mul_apply, h, ← Module.End.mul_apply, majorana_sq,
    Module.End.one_apply, he] at hh
  exact hh

/-- Contribution of one occupied colour or weak mode to the catalogue charge. -/
def modeWeight (i : Mode) : ℝ := if i.val < 3 then -1 / 3 else 1 / 2

/-- The skew generator with one half-weight rotation in each mode plane. -/
def internalY : Matrix Axis Axis ℝ := fun a b ↦
  if a.1 = b.1 then
    if a.2 = b.2 then 0 else if a.2 then modeWeight a.1 / 2 else -(modeWeight a.1 / 2)
  else 0

/-- The sum of occupied weights depends only on the colour and weak counts. -/
theorem weighted_sum (s : Finset Mode) : (∑ i ∈ s, (modeWeight i : ℂ)) =
    -((s.filter (fun i ↦ i.val < 3)).card : ℂ) / 3 +
      ((s.filter (fun i ↦ 3 ≤ i.val)).card : ℂ) / 2 := by
  rw [show -((s.filter (fun i ↦ i.val < 3)).card : ℂ) / 3 =
      ∑ _i ∈ s.filter (fun i ↦ i.val < 3), (-1/3 : ℂ) by simp; ring,
    show ((s.filter (fun i ↦ 3 ≤ i.val)).card : ℂ) / 2 =
      ∑ _i ∈ s.filter (fun i ↦ 3 ≤ i.val), (1/2 : ℂ) by simp; ring]
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val < 3 <;> simp [modeWeight, h, not_lt.mp, show 3 ≤ i.val ↔ ¬ i.val < 3 by omega]

/-- The spin lift in the chosen bivector normalization gives the anti-Hermitian charge. -/
theorem Y_lift : spinGenerator internalY = I • catalogueY := by
  have hz : (∑ i, (modeWeight i : ℂ)) = 0 := by
    rw [weighted_sum]
    have h1 : ((Finset.univ : Finset Mode).filter (fun i ↦ i.val < 3)).card = 3 := by decide
    have h2 : ((Finset.univ : Finset Mode).filter (fun i ↦ 3 ≤ i.val)).card = 2 := by decide
    rw [h1, h2]
    norm_num
  have cross : (∑ p ∈ (Finset.univ : Finset (Mode × Mode)).filter (fun p ↦ p.1 < p.2),
      crossTerm internalY p.1 p.2) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    simp [crossTerm, internalY, h.ne]
  unfold spinGenerator
  refine Eq.trans (congrArg (fun z ↦ _ + z) cross) ?_
  rw [add_zero]
  apply LinearMap.ext
  intro v
  funext s
  rw [LinearMap.sum_apply, Finset.sum_apply]
  simp only [LinearMap.smul_apply, Pi.smul_apply, same_mode, smul_eq_mul]
  have hweight : (hyperchargeY (label s) : ℂ) = ∑ i ∈ s.val, (modeWeight i : ℂ) := by
    rw [(label_weights s).1, weighted_sum]
    simp [colors, weaks]
  change _ = I * ((hyperchargeY (label s) : ℂ) * v s)
  rw [hweight]
  calc
    _ = ∑ i : Mode, ((if i ∈ s.val then (modeWeight i : ℂ) else 0) -
          (modeWeight i : ℂ) / 2) * (I * v s) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [internalY, if_true, Bool.false_eq_true, if_false, ofReal_neg, ofReal_div,
        ofReal_ofNat]
      split <;> ring
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div, hz, zero_div,
        sub_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      ring

theorem internalY_skew (i j : Axis) : internalY i j = -internalY j i := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  by_cases h : i = j
  · subst j; cases a <;> cases b <;> simp [internalY]
  simp [internalY, h, Ne.symm h]

/-- For every axis order, some four-plus-six source turn fails to commute with this charge. -/
theorem internalY_source (π : AxisOrder) : ¬ SourceCommutant π internalY := by
  intro h
  have he := congrFun (congrFun (source_skew_zero h internalY_skew) (0, false)) (0, true)
  norm_num [internalY, modeWeight] at he

/-! ## Commutation on the real axes -/

/-- The diagonal half-weight, constant on both axes of each mode. -/
def weightOp : Matrix Axis Axis ℝ := Matrix.diagonal (fun x ↦ modeWeight x.1 / 2)

theorem weight_pol : Commute weightOp polarization := by
  show weightOp * polarization = polarization * weightOp
  ext i j
  rw [weightOp, Matrix.diagonal_mul, Matrix.mul_diagonal, polarization]
  split
  · subst j; simp [mul_comm]
  · simp

theorem Y_fact : internalY = weightOp * polarization := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [weightOp, Matrix.diagonal_mul]
  by_cases h : i = j
  · subst j; cases a <;> cases b <;> simp [internalY, polarization]
  simp [internalY, polarization, h, Ne.symm h]

theorem Y_sq : internalY * internalY = -(weightOp * weightOp) := by
  rw [Y_fact, Matrix.mul_assoc, ← Matrix.mul_assoc polarization, ← weight_pol.eq,
    Matrix.mul_assoc weightOp polarization, polarization_sq]
  simp

/-- Entries between colour and weak axes vanish in both directions. -/
def Separate (A : Matrix Axis Axis ℝ) : Prop :=
  ∀ i j : Axis, (i.1.val < 3 ↔ j.1.val < 3) ∨ A i j = 0

/-- The two squared half-weights are distinct, so commuting with the square forces
separation. The half-weights are nonzero, which then lets us cancel them to recover
commutation with the polarization. This criterion applies to arbitrary real matrices. -/
theorem Y_separate (A : Matrix Axis Axis ℝ) :
    Commute A internalY ↔ Commute A polarization ∧ Separate A := by
  have hw (h : Separate A) : Commute A weightOp := by
    show A * weightOp = weightOp * A
    ext i j
    rw [weightOp, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases h i j with e | e
    · simp only [modeWeight, e, mul_comm]
    simp [e]
  have hp : A * internalY = internalY * A →
      Commute A weightOp → Commute A polarization := by
    intro h k
    rw [Y_fact, ← Matrix.mul_assoc, k.eq, Matrix.mul_assoc, Matrix.mul_assoc] at h
    show A * polarization = polarization * A
    ext i j
    have he := congrFun (congrFun h i) j
    rw [weightOp, Matrix.diagonal_mul, Matrix.diagonal_mul] at he
    apply mul_left_cancel₀ _ he
    unfold modeWeight
    split <;> norm_num
  constructor
  · intro h
    have he := h.mul_right h
    rw [Y_sq] at he
    have hs : Separate A := by
      intro i j
      have hi := congrFun (congrFun he.eq i) j
      simp only [weightOp, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, neg_inj,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, modeWeight] at hi
      by_cases x : i.1.val < 3 <;> by_cases y : j.1.val < 3 <;>
        simp [x, y] at hi ⊢ <;> linarith
    exact ⟨hp h.eq (hw hs), hs⟩
  rintro ⟨h, k⟩
  rw [Y_fact]
  exact (hw k).mul_right h

/-- A connected four-mode block must cross the colour/weak split. -/
theorem crossing {ι : Type} (A : ι → Matrix Axis Axis ℝ)
    (e : Fin 4 ↪ Mode)
    (h : ∀ k : Fin 3, ∃ r b c, A r (e k.castSucc, b) (e k.succ, c) ≠ 0) :
    ¬ ∀ r, Commute (A r) internalY := by
  intro hc
  have edge (k : Fin 3) : (e k.castSucc).val < 3 ↔ (e k.succ).val < 3 := by
    obtain ⟨r, b, c, hn⟩ := h k
    exact (((Y_separate _).mp (hc r)).2 _ _).resolve_right hn
  have h01 : (e 0).val < 3 ↔ (e 1).val < 3 := edge 0
  have h12 : (e 1).val < 3 ↔ (e 2).val < 3 := edge 1
  have h23 : (e 2).val < 3 ↔ (e 3).val < 3 := edge 2
  have hall : ∀ i : Fin 4, (e i).val < 3 ↔ (e 0).val < 3 := by
    intro i
    fin_cases i
    · exact Iff.rfl
    · exact h01.symm
    · exact (h01.trans h12).symm
    · exact ((h01.trans h12).trans h23).symm
  let s := (Finset.univ : Finset Mode).filter (fun j ↦ j.val < 3 ↔ (e 0).val < 3)
  have he : Finset.univ.map e ⊆ s := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall j⟩
  have h4 : 4 ≤ s.card := by simpa using Finset.card_le_card he
  have h3 : s.card ≤ 3 := by
    by_cases hz : (e 0).val < 3
    · simp only [s, hz, iff_true]; decide
    · simp only [s, hz, iff_false]; decide
  omega

/-- Relabel the five modes of the doubled action while keeping each axis pair together. -/
def permutedPair (σ : Equiv.Perm Mode) (r : Turn) : Matrix Axis Axis ℝ :=
  fun x y ↦ doubled r 1 (σ.symm x.1, x.2) (σ.symm y.1, y.2)

/-- The path through modes 0, 1, 3, 2 survives every relabelling. At least one turn
fails to commute with the fixed real hypercharge generator. -/
theorem paired_order (σ : Equiv.Perm Mode) :
    ¬ ∀ r, Commute (permutedPair σ r) internalY := by
  let e : Fin 4 ↪ Mode := ⟨fun i ↦ σ ((Equiv.swap (2 : Fin 4) 3 i).castSucc),
    σ.injective.comp ((Fin.castSucc_injective _).comp (Equiv.swap _ _).injective)⟩
  apply crossing _ e
  intro k
  fin_cases k
  · refine ⟨.leftI, false, false, ?_⟩
    simp +decide [permutedPair, e, doubled, generator_leftI, copyAxes_value, planeRotation,
      Matrix.single_apply]
  · refine ⟨.leftJ, false, false, ?_⟩
    simp +decide [permutedPair, e, doubled, generator_leftJ, copyAxes_value, planeRotation,
      Matrix.single_apply]
  · refine ⟨.leftI, false, false, ?_⟩
    simp +decide [permutedPair, e, doubled, generator_leftI, copyAxes_value, planeRotation]

/-! ## A spinor matrix element in the original ordering -/

/-- Sum of the two bivectors acting on corresponding axes of a pair of modes. -/
def pairOp (i j : Mode) : Module.End ℂ State :=
  bivector (i, false) (j, false) + bivector (i, true) (j, true)

theorem paired_generator : spinGenerator (doubled .leftI 1) =
    -pairOp 0 1 + -pairOp 2 3 := by
  let A := doubled .leftI 1
  have he (i j : Mode) (a b : Bool) :
      A (i, a) (j, b) =
        (if i = 1 ∧ j = 0 ∧ a = b then 1 else 0) +
        (if i = 3 ∧ j = 2 ∧ a = b then 1 else 0) -
        (if i = 0 ∧ j = 1 ∧ a = b then 1 else 0) -
        (if i = 2 ∧ j = 3 ∧ a = b then 1 else 0) := by
    cases a <;> cases b <;>
      simp [A, doubled, generator_leftI, planeRotation, copyAxes_value, Matrix.single_apply, eq_comm,
        show (0 : Fin 4).castSucc = 0 by rfl, show (1 : Fin 4).castSucc = 1 by rfl,
        show (2 : Fin 4).castSucc = 2 by rfl, show (3 : Fin 4).castSucc = 3 by rfl] <;> ring
  let S := (Finset.univ : Finset (Mode × Mode)).filter (fun p ↦ p.1 < p.2)
  change (∑ i : Mode, (A (i, false) (i, true) : ℂ) • bivector (i, false) (i, true)) +
    ∑ p ∈ S, crossTerm A p.1 p.2 = _
  have hc (p : Mode × Mode) (hp : p ∈ S) :
      crossTerm A p.1 p.2 =
        (if p = (0, 1) then -pairOp 0 1 else 0) +
        (if p = (2, 3) then -pairOp 2 3 else 0) := by
    rcases p with ⟨i, j⟩
    have h : i < j := (Finset.mem_filter.mp hp).2
    have h10 : ¬(i = 1 ∧ j = 0) := by rintro ⟨rfl, rfl⟩; revert h; decide
    have h32 : ¬(i = 3 ∧ j = 2) := by rintro ⟨rfl, rfl⟩; revert h; decide
    by_cases ha : i = 0 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := ha
      simp +decide [crossTerm, he, pairOp, add_comm]
      module
    by_cases hb : i = 2 ∧ j = 3
    · obtain ⟨rfl, rfl⟩ := hb
      simp +decide [crossTerm, he, pairOp, add_comm]
      module
    simp [crossTerm, he, h10, h32, ha, hb]
  rw [Finset.sum_congr (s₁ := S) rfl hc, Finset.sum_add_distrib]
  simp [he, show (0, 1) ∈ S by decide, show (2, 3) ∈ S by decide]

/-- The chosen anti-up state in the catalogue. -/
def upBlade : Blade := ⟨{0, 2}, by decide⟩

/-- The chosen quark-doublet component in the catalogue. -/
def quarkBlade : Blade := ⟨{0, 3}, by decide⟩

/-- The quark row of the doubled left I lift has exactly two contributing blades. -/
theorem evaluate_pair (v : State) :
    spinGenerator (doubled .leftI 1) v quarkBlade = 2 * (v upBlade - v ⟨{1, 3}, by decide⟩) := by
  rw [paired_generator]
  have he (a b : Axis) (s : Blade) :
      bivector a b v s = majorana a (majorana b (extendEven v)) s.val := rfl
  have hm (i : Mode) (b : Bool) (u : Occupation) (s : Finset Mode) :
      majorana (i, b) u s = (-1 : ℂ) ^ (s.filter (· < i)).card *
        (if b then if i ∈ s then I else -I else 1) *
        u (if i ∈ s then s.erase i else insert i s) := rfl
  have h01 (b : Bool) :
      bivector (0, b) (1, b) v quarkBlade = v ⟨{1, 3}, by decide⟩ := by
    rw [he, hm, hm]
    cases b <;> simp +decide [quarkBlade, extendEven, ← mul_assoc, I_mul_I]
  have h23 (b : Bool) : bivector (2, b) (3, b) v quarkBlade = -v upBlade := by
    rw [he, hm, hm]
    cases b <;> simp +decide [quarkBlade, upBlade, extendEven, ← mul_assoc, I_mul_I] <;>
      apply congrArg v <;> apply Subtype.ext <;> decide
  simp [pairOp, h01, h23]
  ring

/-- The entry from the anti-up state to the quark state is twice the charge difference
`-2/3 - 1/6` in the normalization of `spinGenerator`. -/
theorem charged_commutator :
    let S := spinGenerator (doubled .leftI 1)
    (S * catalogueY - catalogueY * S) (Pi.single upBlade 1) quarkBlade = -5 / 3 := by
  dsimp only
  rw [LinearMap.sub_apply, Pi.sub_apply, Module.End.mul_apply, Module.End.mul_apply, evaluate_pair]
  have hh (v : State) (s : Blade) : catalogueY v s = (hyperchargeY (label s) : ℂ) * v s := rfl
  rw [hh, hh, hh, evaluate_pair, show label upBlade = .u_R_bar by decide,
    show label quarkBlade = .Q_L by decide]
  norm_num [hyperchargeY, Pi.single_apply, show (⟨{1, 3}, by decide⟩ : Blade) ≠ upBlade by decide]

/-- The specified doubled left I lift changes catalogue charge. -/
theorem doubled_charge : ¬ Commute (spinGenerator (doubled .leftI 1)) catalogueY := by
  intro h
  have he := charged_commutator
  dsimp only at he
  rw [h.eq, sub_self] at he
  norm_num at he

/-- The same lift fails to commute with the spin lift of the real charge generator. -/
theorem doubled_internal :
    ¬ Commute (spinGenerator (doubled .leftI 1)) (spinGenerator internalY) := by
  rw [Y_lift]
  intro h
  apply doubled_charge
  have hh := h.smul_right (-I)
  simpa [smul_smul] using hh

end
end SKEFTHawking.Spin10.Exterior
