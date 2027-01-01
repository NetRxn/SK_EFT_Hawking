/-
The logical qubits, the loop operators and the ground space of the toric code.

Results for the `L × L` torus, for every `L ≥ 1`.

* `ToricCode.logicalZEquiv`, `ToricCode.logicalXEquiv`: the two winding numbers modulo two identify
  the closed loops modulo sums of faces with `(ZMod 2)²`, and the same on the dual lattice. So there
  are two logical qubits; `numLogical_code` in `ToricCeiling` has this count from the ranks.
* `ToricCode.dotProduct_eq_winding`: the number of common edges of a loop and a dual loop is, modulo
  two, the dot product of their winding numbers. `ToricCode.overlap_perfect`: this pairing of
  classes is perfect.
* `ToricCode.binSupp_primalLoop_inter_dualLoop`, `ToricCode.pauliXZ_primalLoop_mul_dualLoop`: a
  straight loop and a straight dual loop that cross meet in one edge, and their operators
  anticommute.
* `ToricCode.finrank_stabilizedSpace_code`: the states fixed by all star and face operators form a
  space of dimension four. By `CSSCode.posSemidef_codeHamiltonian_add` and
  `CSSCode.codeHamiltonian_mulVec_eq_iff` this is, for a coupling `J > 0`, the space of lowest
  energy of the code Hamiltonian.

For any CSS code: `CSSCode.finrank_logicalXClasses`, `CSSCode.finrank_logicalZClasses` (the number
of logical qubits is the dimension of the closed vectors modulo the row space), and
`CSSCode.finrank_stabilizedSpace` (the stabilized space has dimension `2 ^ k`).

Small tori. For `L = 1` each edge begins and ends at the same vertex, and both check matrices vanish
(`ToricCode.checkMatrices_one`). All operators of the two qubits are then logical and the results
say `4 = 2²`. For `L = 2` neighbouring vertices are joined by two different edges, and for every
`L ≥ 2` each check contains four different edges (`ToricCode.card_check_eq_four`). No case is
excluded from the results above.

Limits. The sign of two crossing loops is a statement about operators on the whole torus. A
braiding in the sense of anyon theory, which moves an excitation around another one, is not derived.
The spectrum of the Hamiltonian above the lowest energy is not discussed.

These are textbook facts: A. Kitaev, Ann. Phys. 303, 2 (2003); E. Dennis, A. Kitaev, A. Landahl
and J. Preskill, J. Math. Phys. 43, 4452 (2002). Nothing here is claimed as new.
-/

import SKEFTHawking.FaultTolerance.JointBath
import SKEFTHawking.FaultTolerance.ToricCeiling

namespace SKEFTHawking.FaultTolerance

open Finset Matrix Module

/-- Two operators of `Z` type commute, and two operators of `X` type commute, on any finite set of
qubits. -/
theorem commute_pauliXZ_same_type {ι : Type*} [Fintype ι] [DecidableEq ι] (c c' : Bits ι) :
    Commute (pauliXZ (0, c)) (pauliXZ (0, c')) ∧ Commute (pauliXZ (c, 0)) (pauliXZ (c', 0)) := by
  constructor
  · rw [Commute, SemiconjBy, pauliXZ_mul, pauliXZ_mul, dotProduct_zero, dotProduct_zero, add_comm]
  · rw [Commute, SemiconjBy, pauliXZ_mul, pauliXZ_mul, zero_dotProduct, zero_dotProduct, add_comm]

/-! ### Logical classes and stabilized states of a CSS code -/

namespace CSSCode

open scoped ComplexOrder

section Classes

variable {ι ρ ρ' : Type*} [Fintype ι]

/-- The classes of logical operators of `X` type: closed vectors modulo the `X` stabilizers. -/
abbrev LogicalXClasses (Q : CSSCode ρ ρ' ι) : Type _ :=
  ↥Q.cycleX ⧸ (rowSpace Q.HX).submoduleOf Q.cycleX

/-- The classes of logical operators of `Z` type: closed vectors modulo the `Z` stabilizers. -/
abbrev LogicalZClasses (Q : CSSCode ρ ρ' ι) : Type _ :=
  ↥Q.cycleZ ⧸ (rowSpace Q.HZ).submoduleOf Q.cycleZ

/-- The number of logical qubits is the dimension of the space of `X` type classes. -/
theorem finrank_logicalXClasses (Q : CSSCode ρ ρ' ι) :
    finrank (ZMod 2) Q.LogicalXClasses = Q.numLogical := by
  rw [Submodule.finrank_quotient, (Submodule.submoduleOfEquivOfLe Q.rowSpace_HX_le).finrank_eq]
  rfl

/-- The number of logical qubits is the dimension of the space of `Z` type classes. -/
theorem finrank_logicalZClasses (Q : CSSCode ρ ρ' ι) :
    finrank (ZMod 2) Q.LogicalZClasses = Q.numLogical :=
  Q.swap.finrank_logicalXClasses.trans Q.numLogical_swap

end Classes

section States

variable {ι ρ ρ' : Type*} [Fintype ι] [DecidableEq ι]

/-- The states fixed by every check operator, `X(a)` for the rows `a` of `HX` and `Z(b)` for the
rows `b` of `HZ`. A state is a function on the basis vectors, which are the bit strings. -/
def stabilizedSpace (Q : CSSCode ρ ρ' ι) : Submodule ℂ (Bits ι → ℂ) where
  carrier := {ψ | (∀ r, pauliXZ (Q.HX r, 0) *ᵥ ψ = ψ) ∧ ∀ r, pauliXZ (0, Q.HZ r) *ᵥ ψ = ψ}
  add_mem' ha hb := ⟨fun r => by rw [mulVec_add, ha.1 r, hb.1 r],
    fun r => by rw [mulVec_add, ha.2 r, hb.2 r]⟩
  zero_mem' := ⟨fun _ => mulVec_zero _, fun _ => mulVec_zero _⟩
  smul_mem' c ψ hψ := ⟨fun r => by rw [mulVec_smul, hψ.1 r], fun r => by rw [mulVec_smul, hψ.2 r]⟩

/-- Membership in `stabilizedSpace`. -/
theorem mem_stabilizedSpace {Q : CSSCode ρ ρ' ι} {ψ : Bits ι → ℂ} : ψ ∈ Q.stabilizedSpace ↔
    (∀ r, pauliXZ (Q.HX r, 0) *ᵥ ψ = ψ) ∧ ∀ r, pauliXZ (0, Q.HZ r) *ᵥ ψ = ψ := Iff.rfl

/-- The labels that fix a state and have no sign between them are closed under addition. -/
private theorem fixed_of_span {H : Matrix ρ ι (ZMod 2)} {f : Bits ι →+ PauliLabel ι}
    (hf : ∀ a b, (f a).2 ⬝ᵥ (f b).1 = 0) {ψ : Bits ι → ℂ} (h : ∀ r, pauliXZ (f (H r)) *ᵥ ψ = ψ)
    {a : Bits ι} (ha : a ∈ rowSpace H) : pauliXZ (f a) *ᵥ ψ = ψ := by
  unfold rowSpace at ha
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨r, rfl⟩ := hx; exact h r
  | zero => rw [map_zero, pauliXZ_zero, one_mulVec]
  | add x y _ _ hx hy =>
    have h1 := pauliXZ_mul (f x) (f y)
    rw [hf, bitSign_zero, one_smul, ← map_add] at h1
    rw [← h1, ← mulVec_mulVec, hy, hx]
  | smul c x _ hx =>
    have hc : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases hc c with rfl | rfl
    · rw [zero_smul, map_zero, pauliXZ_zero, one_mulVec]
    · rwa [one_smul]

/-- A state fixed by the check operators is fixed by all stabilizers. -/
theorem pauliXZ_mulVec_of_mem_stabilizedSpace {Q : CSSCode ρ ρ' ι} {ψ : Bits ι → ℂ}
    (hψ : ψ ∈ Q.stabilizedSpace) {e : PauliLabel ι}
    (he : e ∈ (rowSpace Q.HX).prod (rowSpace Q.HZ)) : pauliXZ e *ᵥ ψ = ψ := by
  have h1 := fixed_of_span (f := AddMonoidHom.inl (Bits ι) (Bits ι))
    (fun _ _ => zero_dotProduct _) hψ.1 he.1
  have h2 := fixed_of_span (f := AddMonoidHom.inr (Bits ι) (Bits ι))
    (fun _ _ => dotProduct_zero _) hψ.2 he.2
  have h3 := pauliXZ_mul ((e.1, 0) : PauliLabel ι) (0, e.2)
  rw [zero_dotProduct, bitSign_zero, one_smul, Prod.mk_add_mk, add_zero, zero_add] at h3
  rw [← Prod.mk.eta (p := e), ← h3, ← mulVec_mulVec]
  exact (congrArg _ h2).trans h1

/-- The stabilized states are the encoded states. -/
theorem stabilizedSpace_eq_range (Q : CSSCode ρ ρ' ι) {n : ℕ} {V : Matrix (Bits ι) (Fin n) ℂ}
    (hV : IsCodeIsometry (rowSpace Q.HX) (rowSpace Q.HZ) V) :
    Q.stabilizedSpace = LinearMap.range V.mulVecLin := by
  classical
  ext ψ
  rw [LinearMap.mem_range]
  constructor
  · intro hψ
    have hP : codeProjector (rowSpace Q.HX) (rowSpace Q.HZ) *ᵥ ψ = ψ := by
      have h : ∀ e : PauliLabel ι, (if e ∈ (rowSpace Q.HX).prod (rowSpace Q.HZ) then pauliXZ e
          else 0) *ᵥ ψ = if e ∈ (rowSpace Q.HX).prod (rowSpace Q.HZ) then ψ else 0 := fun e => by
        split
        · next he => exact pauliXZ_mulVec_of_mem_stabilizedSpace hψ he
        · exact zero_mulVec _
      unfold codeProjector
      rw [smul_mulVec, sum_mulVec]
      simp only [h]
      rw [← sum_filter, sum_const, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      exact (congrArg (· • _) (inv_mul_cancel₀ card_labels_ne_zero)).trans (one_smul _ _)
    exact ⟨Vᴴ *ᵥ ψ, by rw [mulVecLin_apply, mulVec_mulVec, hV.range, hP]⟩
  · rintro ⟨φ, rfl⟩
    have h : ∀ e ∈ (rowSpace Q.HX).prod (rowSpace Q.HZ), pauliXZ e *ᵥ (V *ᵥ φ) = V *ᵥ φ :=
      fun e he => by rw [mulVec_mulVec, hV.pauliXZ_mul Q.rowSpace_orthogonal he]
    exact ⟨fun r => h (Q.HX r, 0) ⟨Submodule.subset_span ⟨r, rfl⟩, zero_mem _⟩,
      fun r => h (0, Q.HZ r) ⟨zero_mem _, Submodule.subset_span ⟨r, rfl⟩⟩⟩

/-- **The states fixed by all checks of a CSS code with `k` logical qubits form a space of dimension
`2 ^ k`.** -/
theorem finrank_stabilizedSpace (Q : CSSCode ρ ρ' ι) :
    finrank ℂ Q.stabilizedSpace = 2 ^ Q.numLogical := by
  obtain ⟨n, V, hV⟩ := exists_isCodeIsometry Q.rowSpace_orthogonal
  have hinj : Function.Injective V.mulVecLin := fun φ φ' h => by
    have h1 := congrArg (Vᴴ *ᵥ ·) h
    simpa only [mulVecLin_apply, mulVec_mulVec, hV.isometry, one_mulVec] using h1
  rw [Q.stabilizedSpace_eq_range hV, LinearMap.finrank_range_of_inj hinj, finrank_fin_fun]
  have h1 := hV.dim_eq
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := rowSpace Q.HX),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := rowSpace Q.HZ),
    Nat.card_zmod, ← Q.numLogical_add, pow_add, pow_add, mul_assoc] at h1
  push_cast at h1
  rw [mul_div_cancel_right₀ _ (by positivity)] at h1
  exact_mod_cast h1

/-- Operators of closed vectors map stabilized states to stabilized states. -/
theorem pauliXZ_mulVec_mem_stabilizedSpace {Q : CSSCode ρ ρ' ι} {e : PauliLabel ι}
    (hX : e.1 ∈ Q.cycleX) (hZ : e.2 ∈ Q.cycleZ) {ψ : Bits ι → ℂ} (hψ : ψ ∈ Q.stabilizedSpace) :
    pauliXZ e *ᵥ ψ ∈ Q.stabilizedSpace := by
  have key : ∀ f : PauliLabel ι, f.2 ⬝ᵥ e.1 = 0 → e.2 ⬝ᵥ f.1 = 0 → pauliXZ f *ᵥ ψ = ψ →
      pauliXZ f *ᵥ (pauliXZ e *ᵥ ψ) = pauliXZ e *ᵥ ψ := fun f h1 h2 h3 => by
    have h4 : pauliXZ f * pauliXZ e = pauliXZ e * pauliXZ f := by
      rw [pauliXZ_mul, pauliXZ_mul, h1, h2, add_comm]
    rw [mulVec_mulVec, h4, ← mulVec_mulVec, h3]
  refine ⟨fun r => key _ (zero_dotProduct _) ?_ (hψ.1 r),
    fun r => key _ ?_ (dotProduct_zero _) (hψ.2 r)⟩
  · rw [dotProduct_comm]; exact congrFun (mem_cycleZ.1 hZ) r
  · exact congrFun (mem_cycleX.1 hX) r

end States

/-! ### The code Hamiltonian -/

section Hamiltonian

variable {ι ρ ρ' : Type*} [Fintype ι] [DecidableEq ι]

/-- For a Hermitian `S` with `S² = 1` the operator `1 - S` is positive semidefinite. -/
private theorem posSemidef_one_sub {S : Matrix (Bits ι) (Bits ι) ℂ} (h1 : Sᴴ = S) (h2 : S * S = 1) :
    (1 - S).PosSemidef := by
  have h : 1 - S = (2⁻¹ : ℝ) • ((1 - S)ᴴ * (1 - S)) := by
    have h3 : (1 - S)ᴴ * (1 - S) = (2 : ℝ) • (1 - S) := by
      rw [conjTranspose_sub, conjTranspose_one, h1, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        h2, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, two_smul]
      abel
    rw [h3, smul_smul]; norm_num
  rw [h]
  exact (posSemidef_conjTranspose_mul_self _).smul (by norm_num)

/-- The operator of a label without sign is Hermitian with square one. -/
private theorem pauliXZ_involution {e : PauliLabel ι} (he : e.2 ⬝ᵥ e.1 = 0) :
    (pauliXZ e)ᴴ = pauliXZ e ∧ pauliXZ e * pauliXZ e = 1 := by
  have h : (pauliXZ e)ᴴ = pauliXZ e := by rw [pauliXZ_conjTranspose, he, bitSign_zero, one_smul]
  have h1 := pauliXZ_isometry e
  rw [h] at h1
  exact ⟨h, h1⟩

/-- The energy `1 - S` of each check operator `S` is positive semidefinite. -/
private theorem posSemidef_one_sub_check (Q : CSSCode ρ ρ' ι) :
    (∀ r, (1 - pauliXZ (Q.HX r, 0)).PosSemidef) ∧ ∀ r, (1 - pauliXZ (0, Q.HZ r)).PosSemidef :=
  ⟨fun r => by
    obtain ⟨h1, h2⟩ := pauliXZ_involution (e := (Q.HX r, 0)) (zero_dotProduct _)
    exact posSemidef_one_sub h1 h2, fun r => by
    obtain ⟨h1, h2⟩ := pauliXZ_involution (e := (0, Q.HZ r)) (dotProduct_zero _)
    exact posSemidef_one_sub h1 h2⟩

variable [Fintype ρ] [Fintype ρ']

omit [DecidableEq ι] in
/-- The code Hamiltonian, raised by `J` for each check, is `J` times the sum of `1 - S` over the
check operators `S`. -/
private theorem codeHamiltonian_add (Q : CSSCode ρ ρ' ι) (J : ℝ) :
    Q.codeHamiltonian J + ((J * (Fintype.card ρ + Fintype.card ρ') : ℝ) : ℂ) • 1 =
      J • (∑ r, (1 - pauliXZ (Q.HX r, 0)) + ∑ r, (1 - pauliXZ (0, Q.HZ r))) := by
  rw [codeHamiltonian, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_univ, card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, ← Complex.coe_smul J]
  push_cast
  module

/-- **The energy is at least `-J` for each check.** -/
theorem posSemidef_codeHamiltonian_add (Q : CSSCode ρ ρ' ι) {J : ℝ} (hJ : 0 ≤ J) :
    (Q.codeHamiltonian J +
      ((J * (Fintype.card ρ + Fintype.card ρ') : ℝ) : ℂ) • 1).PosSemidef := by
  rw [codeHamiltonian_add]
  obtain ⟨hX, hZ⟩ := Q.posSemidef_one_sub_check
  exact ((posSemidef_sum _ fun r _ => hX r).add (posSemidef_sum _ fun r _ => hZ r)).smul hJ

/-- **The stabilized states are the states of lowest energy.** For `J > 0` a state is fixed by all
checks if and only if the code Hamiltonian multiplies it by `-J` times the number of checks, the
lowest possible energy by `posSemidef_codeHamiltonian_add`. -/
theorem codeHamiltonian_mulVec_eq_iff (Q : CSSCode ρ ρ' ι) {J : ℝ} (hJ : 0 < J) {ψ : Bits ι → ℂ} :
    Q.codeHamiltonian J *ᵥ ψ = ((-(J * (Fintype.card ρ + Fintype.card ρ')) : ℝ) : ℂ) • ψ ↔
      ψ ∈ Q.stabilizedSpace := by
  obtain ⟨hX, hZ⟩ := Q.posSemidef_one_sub_check
  have h1 : Q.codeHamiltonian J *ᵥ ψ = ((-(J * (Fintype.card ρ + Fintype.card ρ')) : ℝ) : ℂ) • ψ ↔
      (∑ r, (1 - pauliXZ (Q.HX r, 0)) + ∑ r, (1 - pauliXZ (0, Q.HZ r))) *ᵥ ψ = 0 := by
    have h2 := congrArg (· *ᵥ ψ) (Q.codeHamiltonian_add J)
    simp only [add_mulVec (Q.codeHamiltonian J), smul_mulVec, one_mulVec] at h2
    rw [Complex.ofReal_neg, neg_smul, ← add_eq_zero_iff_eq_neg, h2, smul_eq_zero_iff_right hJ.ne']
  rw [h1, mem_stabilizedSpace]
  have hsub : ∀ S : Matrix (Bits ι) (Bits ι) ℂ, (1 - S) *ᵥ ψ = 0 ↔ S *ᵥ ψ = ψ := fun S => by
    rw [sub_mulVec, one_mulVec, sub_eq_zero, eq_comm]
  constructor
  · intro h
    have h2 := congrArg (star ψ ⬝ᵥ ·) h
    simp only [add_mulVec, sum_mulVec, dotProduct_add, dotProduct_sum, dotProduct_zero] at h2
    have hX0 := fun r => (hX r).dotProduct_mulVec_nonneg ψ
    have hZ0 := fun r => (hZ r).dotProduct_mulVec_nonneg ψ
    obtain ⟨h3, h4⟩ := (add_eq_zero_iff_of_nonneg (sum_nonneg fun r _ => hX0 r)
      (sum_nonneg fun r _ => hZ0 r)).1 h2
    rw [sum_eq_zero_iff_of_nonneg fun r _ => hX0 r] at h3
    rw [sum_eq_zero_iff_of_nonneg fun r _ => hZ0 r] at h4
    exact ⟨fun r => (hsub _).1 ((hX r).dotProduct_mulVec_zero_iff.1 (h3 r (mem_univ r))),
      fun r => (hsub _).1 ((hZ r).dotProduct_mulVec_zero_iff.1 (h4 r (mem_univ r)))⟩
  · rintro ⟨h2, h3⟩
    rw [add_mulVec, sum_mulVec, sum_mulVec, sum_eq_zero fun r _ => (hsub _).2 (h2 r),
      sum_eq_zero fun r _ => (hsub _).2 (h3 r), add_zero]

end Hamiltonian

end CSSCode

/-! ### Winding numbers -/

namespace ToricCode

variable {L : ℕ}

/-- On the `1 × 1` torus every edge begins and ends at the same vertex and has the same face on both
sides, so both check matrices vanish modulo two. -/
theorem checkMatrices_one : starMatrix (L := 1) = 0 ∧ faceMatrix (L := 1) = 0 := by
  constructor <;> (ext s ⟨a, b⟩; revert s a b; decide)

/-- A straight closed loop on the lattice: the horizontal edges at height `t` for `b = false`, the
vertical edges in the column `t` for `b = true`. -/
def primalLoop (b : Bool) (t : ZMod L) : Edge L → ZMod 2 := fun e =>
  if e.2 = b ∧ (if b then e.1.1 else e.1.2) = t then 1 else 0

/-- A straight closed loop on the dual lattice: the horizontal edges in the column `t` for
`b = false`, the vertical edges at height `t` for `b = true`. -/
def dualLoop (b : Bool) (t : ZMod L) : Edge L → ZMod 2 := fun e =>
  if e.2 = b ∧ (if b then e.1.2 else e.1.1) = t then 1 else 0

/-- The duality of the torus exchanges the two kinds of straight loops. -/
theorem dualLoop_comp_dual (b : Bool) (t : ZMod L) :
    dualLoop b t ∘ dual = primalLoop (!b) (-t) := by
  funext ⟨⟨x, y⟩, b'⟩
  cases b <;> cases b' <;> simp [dualLoop, primalLoop, dual, neg_eq_iff_eq_neg]

variable [NeZero L]

/-- For `L ≥ 2` every star and every face contains exactly four edges. -/
theorem card_check_eq_four (hL : 2 ≤ L) (s : Site L) :
    (univ.filter fun e : Edge L => starMatrix s e ≠ 0).card = 4 ∧
      (univ.filter fun e : Edge L => faceMatrix s e ≠ 0).card = 4 := by
  classical
  have : Fact (1 < L) := ⟨hL⟩
  have h1 : ∀ a : ZMod L, a ≠ a - 1 := fun a h => one_ne_zero (sub_eq_self.1 h.symm)
  have hstar : ∀ s : Site L, (univ.filter fun e : Edge L => starMatrix s e ≠ 0).card = 4 := by
    rintro ⟨u, v⟩
    have h2 : (univ.filter fun e : Edge L => starMatrix (u, v) e ≠ 0) =
        {((u, v), false), ((u - 1, v), false), ((u, v), true), ((u, v - 1), true)} := by
      ext ⟨a, b⟩
      rw [mem_filter, and_iff_right (mem_univ _)]
      cases b
      · by_cases h3 : a = (u, v)
        · subst h3; simp [starMatrix, h1 u]
        · simp [starMatrix, h3]
      · by_cases h3 : a = (u, v)
        · subst h3; simp [starMatrix, h1 v]
        · simp [starMatrix, h3]
    rw [h2, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [h1 v]
    · simp
    · simp [h1 u]
  refine ⟨hstar s, ?_⟩
  rw [← hstar (-s)]
  exact card_equiv dual fun e => by simp [starMatrix_dual]

/-- The winding numbers modulo two of a loop on the lattice, read off at two fixed lines: the number
of its horizontal edges in the column `x = 0`, and of its vertical edges at the height `y = 0`. For
closed loops every other column and height gives the same numbers, because the loop differs from
straight loops by faces (`windingZ_eq_zero_iff`). -/
def windingZ : (Edge L → ZMod 2) →ₗ[ZMod 2] ZMod 2 × ZMod 2 where
  toFun c := (∑ y, c ((0, y), false), ∑ x, c ((x, 0), true))
  map_add' c d := by simp [sum_add_distrib]
  map_smul' a c := by simp [mul_sum]

/-- The winding numbers modulo two of a loop on the dual lattice, read off at two fixed lines: the
number of its horizontal edges at the height `y = 0`, and of its vertical edges in the column
`x = 0`. -/
def windingX : (Edge L → ZMod 2) →ₗ[ZMod 2] ZMod 2 × ZMod 2 where
  toFun c := (∑ x, c ((x, 0), false), ∑ y, c ((0, y), true))
  map_add' c d := by simp [sum_add_distrib]
  map_smul' a c := by simp [mul_sum]

/-- `windingZ` as two sums. -/
theorem windingZ_apply (c : Edge L → ZMod 2) :
    windingZ c = (∑ y, c ((0, y), false), ∑ x, c ((x, 0), true)) := rfl

/-- `windingX` as two sums. -/
theorem windingX_apply (c : Edge L → ZMod 2) :
    windingX c = (∑ x, c ((x, 0), false), ∑ y, c ((0, y), true)) := rfl

/-- The duality exchanges the two kinds of winding numbers and the two directions. -/
theorem windingZ_comp_dual (c : Edge L → ZMod 2) : windingZ (c ∘ dual) = (windingX c).swap := by
  rw [windingZ_apply, windingX_apply, Prod.swap_prod_mk]
  refine Prod.ext ?_ ?_
  · exact Fintype.sum_equiv (Equiv.neg _) _ _ fun y => by simp [dual]
  · exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp [dual]

/-- A loop on the lattice is a sum of faces if and only if both winding numbers vanish. -/
theorem windingZ_eq_zero_iff {c : Edge L → ZMod 2} (hc : (code L).HX *ᵥ c = 0) :
    windingZ c = 0 ↔ c ∈ CSSCode.rowSpace (code L).HZ := by
  constructor
  · intro h
    rw [windingZ_apply, Prod.mk_eq_zero] at h
    exact mem_rowSpace_of_winding_zero hc h.1 h.2
  · have hle : CSSCode.rowSpace (code L).HZ ≤ LinearMap.ker (windingZ (L := L)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨s, rfl⟩
      change windingZ (faceMatrix s) = 0
      rw [windingZ_apply, Prod.mk_eq_zero]
      simp only [faceMatrix, sum_add_distrib]
      rw [sum_shift (fun y => if s = ((0 : ZMod L), y) then (1 : ZMod 2) else 0),
        sum_shift (fun x => if s = (x, (0 : ZMod L)) then (1 : ZMod 2) else 0)]
      exact ⟨CharTwo.add_self_eq_zero _, CharTwo.add_self_eq_zero _⟩
    exact fun h => hle h

/-- A loop on the dual lattice is a sum of stars if and only if both winding numbers vanish. -/
theorem windingX_eq_zero_iff {c : Edge L → ZMod 2} (hc : (code L).HZ *ᵥ c = 0) :
    windingX c = 0 ↔ c ∈ CSSCode.rowSpace (code L).HX := by
  have hswap : windingX c = 0 ↔ windingZ (c ∘ dual) = 0 := by
    rw [windingZ_comp_dual, Prod.ext_iff, Prod.ext_iff, and_comm]; rfl
  constructor
  · intro h
    refine mem_rowSpace_dual ((windingZ_eq_zero_iff ?_).1 (hswap.1 h))
    funext s
    exact (starMatrix_mulVec_dual c s).trans (congrFun hc _)
  · have hle : CSSCode.rowSpace (code L).HX ≤ LinearMap.ker (windingX (L := L)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨s, rfl⟩
      change windingX (starMatrix s) = 0
      have h1 : (starMatrix s : Edge L → ZMod 2) ∘ dual = faceMatrix (-s) := funext fun e => by
        have h := starMatrix_dual (-s) e
        rwa [neg_neg] at h
      have h2 : windingZ (faceMatrix (-s) : Edge L → ZMod 2) = 0 := by
        refine (windingZ_eq_zero_iff ?_).2 (Submodule.subset_span ⟨-s, rfl⟩)
        exact CSSCode.mem_cycleZ.1 ((code L).rowSpace_HZ_le (Submodule.subset_span ⟨-s, rfl⟩))
      rw [← h1, windingZ_comp_dual] at h2
      exact Prod.swap_injective h2
    exact fun h => hle h

/-- Straight loops on the lattice are closed. -/
theorem primalLoop_mem_cycleZ (b : Bool) (t : ZMod L) : primalLoop b t ∈ (code L).cycleZ := by
  refine CSSCode.mem_cycleZ.2 (funext fun s => ?_)
  change (starMatrix *ᵥ primalLoop b t) s = 0
  rw [starMatrix_mulVec]
  cases b <;> simp [primalLoop, CharTwo.add_self_eq_zero]

/-- Straight loops on the dual lattice are closed. -/
theorem dualLoop_mem_cycleX (b : Bool) (t : ZMod L) : dualLoop b t ∈ (code L).cycleX := by
  refine CSSCode.mem_cycleX.2 (funext fun s => ?_)
  have h := starMatrix_mulVec_dual (dualLoop b t) (-s)
  rw [neg_neg, dualLoop_comp_dual] at h
  exact h.symm.trans (congrFun (CSSCode.mem_cycleZ.1 (primalLoop_mem_cycleZ (!b) (-t))) _)

/-- A horizontal loop winds once in the horizontal direction, a vertical one in the vertical
direction. -/
theorem windingZ_primalLoop (b : Bool) (t : ZMod L) :
    windingZ (primalLoop b t) = if b then (0, 1) else (1, 0) := by
  rw [windingZ_apply]
  cases b <;> simp [primalLoop]

/-- The dual loop that crosses the horizontal edges of one column has winding numbers `(1, 0)`, the
one that crosses the vertical edges at one height `(0, 1)`. -/
theorem windingX_dualLoop (b : Bool) (t : ZMod L) :
    windingX (dualLoop b t) = if b then (0, 1) else (1, 0) := by
  rw [windingX_apply]
  cases b <;> simp [dualLoop]

private theorem exists_windingZ (w : ZMod 2 × ZMod 2) :
    windingZ (w.1 • primalLoop false (0 : ZMod L) + w.2 • primalLoop true (0 : ZMod L)) = w := by
  rw [map_add, map_smul, map_smul, windingZ_primalLoop, windingZ_primalLoop]
  simp

private theorem exists_windingX (w : ZMod 2 × ZMod 2) :
    windingX (w.1 • dualLoop false (0 : ZMod L) + w.2 • dualLoop true (0 : ZMod L)) = w := by
  rw [map_add, map_smul, map_smul, windingX_dualLoop, windingX_dualLoop]
  simp

/-! ### The logical classes -/

/-- **The classes of `Z` type are the pairs of winding numbers.** Closed loops, the kernel of
`starMatrix`, modulo the row space of `faceMatrix`. -/
noncomputable def logicalZEquiv (L : ℕ) [NeZero L] :
    (code L).LogicalZClasses ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
  (Submodule.quotEquivOfEq _ _ (by
      ext c
      exact (windingZ_eq_zero_iff (CSSCode.mem_cycleZ.1 c.2)).symm)).trans
    ((windingZ.domRestrict (code L).cycleZ).quotKerEquivOfSurjective fun w =>
      ⟨⟨_, add_mem (Submodule.smul_mem _ _ (primalLoop_mem_cycleZ false 0))
        (Submodule.smul_mem _ _ (primalLoop_mem_cycleZ true 0))⟩, exists_windingZ w⟩)

/-- `logicalZEquiv` sends the class of a loop to its winding numbers. -/
theorem logicalZEquiv_mk (c : (code L).cycleZ) :
    logicalZEquiv L (Submodule.Quotient.mk c) = windingZ (c : Edge L → ZMod 2) := rfl

/-- **The classes of `X` type are the pairs of winding numbers.** Closed loops on the dual lattice,
the kernel of `faceMatrix`, modulo the row space of `starMatrix`. -/
noncomputable def logicalXEquiv (L : ℕ) [NeZero L] :
    (code L).LogicalXClasses ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
  (Submodule.quotEquivOfEq _ _ (by
      ext c
      exact (windingX_eq_zero_iff (CSSCode.mem_cycleX.1 c.2)).symm)).trans
    ((windingX.domRestrict (code L).cycleX).quotKerEquivOfSurjective fun w =>
      ⟨⟨_, add_mem (Submodule.smul_mem _ _ (dualLoop_mem_cycleX false 0))
        (Submodule.smul_mem _ _ (dualLoop_mem_cycleX true 0))⟩, exists_windingX w⟩)

/-- `logicalXEquiv` sends the class of a dual loop to its winding numbers. -/
theorem logicalXEquiv_mk (c : (code L).cycleX) :
    logicalXEquiv L (Submodule.Quotient.mk c) = windingX (c : Edge L → ZMod 2) := rfl

/-! ### Crossings -/

/-- The overlap of a vector with a straight loop is its sum along the loop. -/
theorem primalLoop_dotProduct (b : Bool) (t : ZMod L) (d : Edge L → ZMod 2) :
    primalLoop b t ⬝ᵥ d = if b then ∑ y, d ((t, y), true) else ∑ x, d ((x, t), false) := by
  rw [dotProduct, Fintype.sum_prod_type_right]
  simp only [Fintype.sum_bool, Fintype.sum_prod_type]
  cases b
  · simp [primalLoop]
  · simp only [primalLoop, ite_true, true_and, Bool.false_eq_true, false_and, ite_false, zero_mul,
      sum_const_zero, add_zero, ite_mul, one_mul]
    rw [sum_comm]
    simp

/-- **The overlap counts windings.** A loop `c` and a dual loop `d` have, modulo two, as many common
edges as the dot product of their winding numbers says. -/
theorem dotProduct_eq_winding {c d : Edge L → ZMod 2} (hc : c ∈ (code L).cycleZ)
    (hd : d ∈ (code L).cycleX) : c ⬝ᵥ d =
      (windingZ c).1 * (windingX d).1 + (windingZ c).2 * (windingX d).2 := by
  set s : Edge L → ZMod 2 :=
    (windingZ c).1 • primalLoop false 0 + (windingZ c).2 • primalLoop true 0 with hs
  have hsc : s ∈ (code L).cycleZ := add_mem
    (Submodule.smul_mem _ _ (primalLoop_mem_cycleZ false 0))
    (Submodule.smul_mem _ _ (primalLoop_mem_cycleZ true 0))
  have h1 : c + s ∈ CSSCode.rowSpace (code L).HZ := by
    refine (windingZ_eq_zero_iff (CSSCode.mem_cycleZ.1 (add_mem hc hsc))).1 ?_
    rw [map_add, hs, exists_windingZ]
    exact Prod.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _)
  have h2 : (c + s) ⬝ᵥ d = 0 := mem_dotPerp.1 hd _ h1
  rw [add_dotProduct] at h2
  rw [CharTwo.add_eq_zero.1 h2, hs, add_dotProduct, smul_dotProduct, smul_dotProduct,
    primalLoop_dotProduct, primalLoop_dotProduct, windingX_apply]
  simp

/-- **The overlap pairing of the logical classes is perfect.** A loop that has an even overlap with
every dual loop is a sum of faces, and a dual loop that has an even overlap with every loop is a sum
of stars. -/
theorem overlap_perfect (L : ℕ) [NeZero L] :
    (∀ c ∈ (code L).cycleZ, (∀ d ∈ (code L).cycleX, c ⬝ᵥ d = 0) →
      c ∈ CSSCode.rowSpace (code L).HZ) ∧
    ∀ d ∈ (code L).cycleX, (∀ c ∈ (code L).cycleZ, c ⬝ᵥ d = 0) →
      d ∈ CSSCode.rowSpace (code L).HX := by
  refine ⟨fun c hc h => (windingZ_eq_zero_iff (CSSCode.mem_cycleZ.1 hc)).1 ?_,
    fun d hd h => (windingX_eq_zero_iff (CSSCode.mem_cycleX.1 hd)).1 ?_⟩
  · have h1 := h _ (dualLoop_mem_cycleX false 0)
    have h2 := h _ (dualLoop_mem_cycleX true 0)
    rw [dotProduct_eq_winding hc (dualLoop_mem_cycleX _ _), windingX_dualLoop] at h1 h2
    exact Prod.ext (by simpa using h1) (by simpa using h2)
  · have h1 := h _ (primalLoop_mem_cycleZ false 0)
    have h2 := h _ (primalLoop_mem_cycleZ true 0)
    rw [dotProduct_eq_winding (primalLoop_mem_cycleZ _ _) hd, windingZ_primalLoop] at h1 h2
    exact Prod.ext (by simpa using h1) (by simpa using h2)

/-- **Crossing loops meet in exactly one edge.** The horizontal loop at height `t` and the dual loop
in the column `t'` have the horizontal edge at `(t', t)` in common; the vertical loop in the column
`t` and the dual loop at height `t'` have the vertical edge at `(t, t')` in common. -/
theorem binSupp_primalLoop_inter_dualLoop (b : Bool) (t t' : ZMod L) :
    binSupp (primalLoop b t) ∩ binSupp (dualLoop b t') =
      {((if b then (t, t') else (t', t)), b)} := by
  ext ⟨⟨x, y⟩, b'⟩
  cases b <;> cases b' <;> simp [primalLoop, dualLoop, and_comm]

/-! ### Loop operators -/

/-- **Commutation of loop operators.** The `Z` operator of a loop and the `X` operator of a dual
loop commute up to the sign given by the winding numbers. -/
theorem pauliXZ_cycle_mul {c d : Edge L → ZMod 2} (hc : c ∈ (code L).cycleZ)
    (hd : d ∈ (code L).cycleX) : pauliXZ (0, c) * pauliXZ (d, 0) =
      bitSign ((windingZ c).1 * (windingX d).1 + (windingZ c).2 * (windingX d).2) •
        (pauliXZ (d, 0) * pauliXZ (0, c)) := by
  rw [pauliXZ_mul, pauliXZ_mul, dotProduct_eq_winding hc hd, zero_dotProduct, bitSign_zero,
    one_smul, add_comm ((0, c) : PauliLabel (Edge L))]

/-- **Crossing loop operators anticommute.** The `Z` operator of a straight loop and the `X`
operator of a straight dual loop anticommute if the loops cross (`b = b'`) and commute if they do
not. The loops may be at any positions `t`, `t'`.

The sign `-1` has the value that `ToricCodeCenter` gives to the product of the two exchange phases
of the electric and the magnetic charge in `mutual_statistics_em`; `ToricMutualSign.lean` compares
the two values. There it follows from a table of phases that is a definition. Here it is a property
of operators on the lattice. A braiding in the sense of anyon theory, and with it an identification
of the two numbers, is not derived. -/
theorem pauliXZ_primalLoop_mul_dualLoop (b b' : Bool) (t t' : ZMod L) :
    pauliXZ (0, primalLoop b t) * pauliXZ (dualLoop b' t', 0) =
      (if b = b' then (-1 : ℂ) else 1) •
        (pauliXZ (dualLoop b' t', 0) * pauliXZ (0, primalLoop b t)) := by
  rw [pauliXZ_cycle_mul (primalLoop_mem_cycleZ b t) (dualLoop_mem_cycleX b' t'),
    windingZ_primalLoop, windingX_dualLoop]
  cases b <;> cases b' <;> simp [bitSign_one]

/-! ### The ground space -/

/-- **The ground space of the toric code has dimension four.** The states of the `2 L²` qubits fixed
by every star operator and every face operator form a space of dimension four, for every
`L ≥ 1`. -/
theorem finrank_stabilizedSpace_code (L : ℕ) [NeZero L] :
    finrank ℂ (code L).stabilizedSpace = 4 := by
  rw [CSSCode.finrank_stabilizedSpace, numLogical_code]
  norm_num

/-- **Fourfold degenerate lowest energy.** For `J > 0` the eigenspace of the code Hamiltonian, `-J`
times the sum of all star and face operators, at the energy `-2 J L²` has dimension four. No state
has a lower energy, by `CSSCode.posSemidef_codeHamiltonian_add`. -/
theorem finrank_eigenspace_codeHamiltonian (L : ℕ) [NeZero L] {J : ℝ} (hJ : 0 < J) :
    finrank ℂ (End.eigenspace ((code L).codeHamiltonian J).mulVecLin
      ((-(2 * J * (L : ℝ) ^ 2) : ℝ) : ℂ)) = 4 := by
  have hcard : (-(2 * J * (L : ℝ) ^ 2) : ℝ) =
      -(J * (Fintype.card (Site L) + Fintype.card (Site L))) := by
    rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  have h : End.eigenspace ((code L).codeHamiltonian J).mulVecLin
      ((-(2 * J * (L : ℝ) ^ 2) : ℝ) : ℂ) = (code L).stabilizedSpace := by
    ext ψ
    rw [End.mem_eigenspace_iff, mulVecLin_apply, hcard]
    exact (code L).codeHamiltonian_mulVec_eq_iff hJ
  rw [h, finrank_stabilizedSpace_code]

end ToricCode

end SKEFTHawking.FaultTolerance
