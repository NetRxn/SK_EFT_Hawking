/-
# The gate of a pump carried around a torus-bundle seam is decided by the linking form

Carrying a `p+ip` layer around the circle of a torus bundle with twist `A ∈ SL(2,ℤ)` is expected to
multiply each fibre sector `s ∈ (ℤ/2)²` fixed by `A` by a phase, and so to give a diagonal logical
gate in a three-dimensional `ℤ₂` code. The published construction (Hsin, arXiv:2611.09538, Prop. 4.22 and 4.24) covers
twists of finite order. Issue #573 computes the phase for a general twist by carrying the layer
along a path of gapped layers, one elementary move at a time, and observes a rule: the phase is an
odd number of eighths of a turn exactly when the order-two class dual to `s` has self-linking `1/2`
in the bundle with monodromy `Aᵀ`.

This module proves that rule for every word in the elementary moves whose twist has trace different
from 2, hence (`exists_word`) for every such `A`, from two inputs taken from that computation:

* the table `Move.phase`, in sixteenths of a turn relative to the periodic sector. The entries for
  the shear, its inverse and the quarter turn are floating-point output rounded to the nearest
  multiple of `1/16`, not derived here (a written derivation is recorded on the issue); the inverse
  quarter turn is fixed by the composition law (`Move.phase_quarterInv`);
* the composition law `γ_{BA}(s) = γ_A(s) + γ_B(A s)`, which is the definition of `wordPhase`.

Results:

* `exists_word`: the moves generate `SL(2,ℤ)`.
* `wordPhase_eq_potential`: modulo 8 (sixteenths of a turn) the phase is a coboundary on
  integer vectors, `γ_w(v mod 2) = P(A v) − P(v)` for `v` nonzero modulo 2, with the explicit
  function `potential`. So modulo half a turn the
  phase depends only on `A` (`wordPhase_congr`), not on the word.
* `four_dvd_wordPhase_sub_symp`: on a fixed nonzero sector the phase is `⟨v, A v⟩` modulo 4, with
  `⟨·,·⟩` the determinant pairing of `ℤ²`.
* `linkingForm`: the form `(x, y) ↦ ⟨(B−1)⁻¹x, y⟩ ∈ ℚ/ℤ` on `ℤ²/(B−1)ℤ²`, descended to the quotient,
  symmetric (`linkingForm_symm`), and nondegenerate for `tr B ≠ 2`
  (`linkingForm_nondegenerate`). `existsUnique_dual`: a fixed sector has exactly one dual class;
  it is killed by 2, and nonzero when the sector is.
* `oddEighth_iff`: the rule. `wordPhase_rule` is the sharper form: the phase is `k` eighths for an
  integer `k`, and the self-linking is `k/2` modulo 1.
* `seamGate_phasePauli_iff`: on the qubit spanned by the periodic sector and `s` a relative phase of
  `k` eighths is the gate `T^k`, and conjugating `X` by it gives a phase times a Pauli matrix exactly when the self-linking
  vanishes. `seamGate_iff_pump` compares it with the pumps of `BrownPumpGate`.
* `companionWord_phase`: the twists `[[2m,−1],[1,0]]`, hyperbolic for `m ≥ 2`, give `T^{m−1}` on
  the sector `(1,1)`, so odd powers of `T` exactly for even `m`. `traceSixWord_gate`: the twist
  `[[5,2],[2,1]]` fixes every sector and gives `T† ⊗ T` on the two fibre qubits.

Scope. This is finite algebra. It does not construct the pump across a seam, does not derive the
move table, and does not prove that the phase of a path of layers obeys the composition law. The
identification of `ℤ²/(B−1)ℤ²` for `tr B ≠ 2` with the torsion of the first homology of the bundle,
and of `linkingForm` with its linking form up to orientation, is standard topology, cited and not
formalized (on classes of order two the orientation does not matter). For `tr A = 2` the form on
this quotient is not defined and the rule is not stated. Whether two words for one `A` differ by the
same half turn in every nonzero sector, as a change of spin lift would, is not addressed.

Kernel-pure (`{propext, Classical.choice, Quot.sound}`); no `sorry`, `native_decide`,
`maxHeartbeats` or axiom.
-/
import Mathlib
import SKEFTHawking.BrownPumpGate
set_option autoImplicit false
namespace SKEFTHawking.TorusBundlePump
open Matrix

/-! ## §1. Seam words and their phases -/

/-- A fibre sector: periodic (`0`) or antiperiodic (`1`) along each of the two directions. -/
abbrev Sector := Fin 2 → ZMod 2
/-- The twists. -/
abbrev SL2 := SpecialLinearGroup (Fin 2) ℤ

/-- Reduction of an integer vector to a sector. -/
def red (v : Fin 2 → ℤ) : Sector := fun i => (v i : ZMod 2)

/-- `A` acts on sectors through its reduction mod 2. -/
def act (A : SL2) (s : Sector) : Sector := (A.1.map (Int.castRingHom (ZMod 2))) *ᵥ s

/-- The elementary seam moves: a shear, a quarter turn and their inverses. -/
inductive Move | shear | shearInv | quarter | quarterInv
  deriving DecidableEq

namespace Move
/-- The matrix of a move. -/
def mat : Move → SL2
  | shear => ⟨!![1, 1; 0, 1], by decide⟩
  | shearInv => ⟨!![1, -1; 0, 1], by decide⟩
  | quarter => ⟨!![0, -1; 1, 0], by decide⟩
  | quarterInv => ⟨!![0, 1; -1, 0], by decide⟩

/-- The phase of a move in sector `s`, in sixteenths of a turn relative to the periodic sector.
Input from the computation in issue #573; the inverse moves are determined by `phase_shearInv` and
`phase_quarterInv`. -/
def phase : Move → Sector → ℤ
  | shear, s => if s 1 = 1 then 1 else 0
  | shearInv, s => if s 1 = 1 then -1 else 0
  | quarter, s => if s = 0 then 0 else -2
  | quarterInv, s => if s = 0 then 0 else 2
end Move

/-- The twist of a word. The last move of the list acts first. -/
def wordMat : List Move → SL2
  | [] => 1
  | m :: w => m.mat * wordMat w

/-- The phase of a word, in sixteenths of a turn: `γ_{BA}(s) = γ_A(s) + γ_B(A s)`. -/
def wordPhase : List Move → Sector → ℤ
  | [], _ => 0
  | m :: w, s => wordPhase w s + m.phase (act (wordMat w) s)

theorem Move.phase_shearInv : ∀ s,
    Move.shearInv.phase s = -Move.shear.phase (act Move.shearInv.mat s) := by
  decide

theorem Move.phase_quarterInv : ∀ s,
    Move.quarterInv.phase s = -Move.quarter.phase (act Move.quarterInv.mat s) := by
  decide

theorem red_mulVec (A : SL2) (v : Fin 2 → ℤ) : red (A.1 *ᵥ v) = act A (red v) := by
  funext i
  simp [red, act, mulVec, dotProduct, Fin.sum_univ_two]

theorem act_one (s : Sector) : act 1 s = s := by
  simp [act]

private theorem coe_mul (A B : SL2) : (A * B).1 = A.1 * B.1 := rfl

theorem act_mul (A B : SL2) (s : Sector) : act (A * B) s = act A (act B s) := by
  rw [act, act, act, mulVec_mulVec, ← Matrix.map_mul, coe_mul]

theorem act_zero (A : SL2) : act A 0 = 0 := by simp [act]

theorem wordMat_append (w₁ w₂ : List Move) : wordMat (w₁ ++ w₂) = wordMat w₁ * wordMat w₂ := by
  induction w₁ with
  | nil => simp [wordMat]
  | cons m w ih => simp [wordMat, ih, mul_assoc]

theorem wordPhase_append (w₁ w₂ : List Move) (s : Sector) :
    wordPhase (w₁ ++ w₂) s = wordPhase w₂ s + wordPhase w₁ (act (wordMat w₂) s) := by
  induction w₁ with
  | nil => simp [wordPhase]
  | cons m w ih => simp [wordPhase, ih, wordMat_append, act_mul, add_assoc]

theorem wordPhase_zero (w : List Move) : wordPhase w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons m w ih => cases m <;> simp [wordPhase, ih, act_zero, Move.phase]

/-- Every element of `SL(2,ℤ)` is the matrix of a seam word. -/
theorem exists_word (A : SL2) : ∃ w, wordMat w = A := by
  have hA : A ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  have hS : Move.quarter.mat = ModularGroup.S := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hT : Move.shear.mat = ModularGroup.T := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hS' : Move.quarterInv.mat = ModularGroup.S⁻¹ := by
    rw [← hS]; exact eq_inv_of_mul_eq_one_left (by decide)
  have hT' : Move.shearInv.mat = ModularGroup.T⁻¹ := by
    rw [← hT]; exact eq_inv_of_mul_eq_one_left (by decide)
  induction hA using Subgroup.closure_induction_left with
  | one => exact ⟨[], rfl⟩
  | mul_left x hx y _ ih =>
    obtain ⟨w, rfl⟩ := ih
    rcases hx with rfl | rfl
    · exact ⟨.quarter :: w, by rw [wordMat, hS]⟩
    · exact ⟨.shear :: w, by rw [wordMat, hT]⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨w, rfl⟩ := ih
    rcases hx with rfl | rfl
    · exact ⟨.quarterInv :: w, by rw [wordMat, hS']⟩
    · exact ⟨.shearInv :: w, by rw [wordMat, hT']⟩

/-! ## §2. The potential -/

private abbrev π₂ : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide) (ZMod 2)
private abbrev π₄ : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide) (ZMod 4)

/-- The potential on residues modulo 8. -/
def pot8 (a c : ZMod 8) : ZMod 8 :=
  if (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)) c = 1 then a * c + 2 * c + 4 else 6 + 2 * a - a * c

/-- The potential of an integer vector. On vectors that are not zero modulo 2 its differences are
the seam phases modulo 8. -/
def potential (v : Fin 2 → ℤ) : ZMod 8 := pot8 (v 0) (v 1)

/-- The symplectic (intersection) form on `ℤ²`. -/
def symp (x y : Fin 2 → ℤ) : ℤ := x 0 * y 1 - x 1 * y 0

private lemma red_apply (v : Fin 2 → ℤ) (i : Fin 2) : red v i = π₂ (v i : ZMod 8) := by
  simp [red]

private lemma red_eq_zero_iff (v : Fin 2 → ℤ) :
    red v = 0 ↔ π₂ (v 0 : ZMod 8) = 0 ∧ π₂ (v 1 : ZMod 8) = 0 := by
  rw [funext_iff, Fin.forall_fin_two, red_apply, red_apply]; rfl

private lemma pot8_shear : ∀ a c : ZMod 8,
    pot8 (a + c) c = pot8 a c + (if π₂ c = 1 then 1 else 0) := by decide
private lemma pot8_shearInv : ∀ a c : ZMod 8,
    pot8 (a - c) c = pot8 a c + (if π₂ c = 1 then -1 else 0) := by decide
private lemma pot8_quarter : ∀ a c : ZMod 8, ¬ (π₂ a = 0 ∧ π₂ c = 0) →
    pot8 (-c) a = pot8 a c - 2 := by decide
private lemma pot8_quarterInv : ∀ a c : ZMod 8, ¬ (π₂ a = 0 ∧ π₂ c = 0) →
    pot8 c (-a) = pot8 a c + 2 := by decide

/-- One move changes the potential by its phase. -/
theorem potential_move (m : Move) (v : Fin 2 → ℤ) (hv : red v ≠ 0) :
    potential (m.mat.1 *ᵥ v) = potential v + (m.phase (red v) : ZMod 8) := by
  have hv' := hv
  rw [Ne, red_eq_zero_iff] at hv'
  cases m
  · have := pot8_shear (v 0) (v 1)
    simp only [Move.phase, red_apply, potential, Move.mat, mulVec, dotProduct, Fin.sum_univ_two]
    push_cast
    simpa using this
  · have := pot8_shearInv (v 0) (v 1)
    simp only [Move.phase, red_apply, potential, Move.mat, mulVec, dotProduct, Fin.sum_univ_two]
    push_cast
    simpa [sub_eq_add_neg] using this
  · have := pot8_quarter (v 0) (v 1) hv'
    simp only [Move.phase, ite_eq_right hv, potential, Move.mat, mulVec, dotProduct, Fin.sum_univ_two]
    push_cast
    simpa [sub_eq_add_neg] using this
  · have := pot8_quarterInv (v 0) (v 1) hv'
    simp only [Move.phase, ite_eq_right hv, potential, Move.mat, mulVec, dotProduct, Fin.sum_univ_two]
    push_cast
    simpa using this

theorem act_ne_zero (A : SL2) {s : Sector} (hs : s ≠ 0) : act A s ≠ 0 := fun h => hs (by
  rw [← act_one s, ← inv_mul_cancel A, act_mul, h, act_zero])

/-- **The seam phase is a coboundary modulo half a turn**: `γ_w(v mod 2) = P(A v) − P(v)` in
`ℤ/8`, for every integer vector `v` that is nonzero modulo 2. -/
theorem wordPhase_eq_potential (w : List Move) (v : Fin 2 → ℤ) (hv : red v ≠ 0) :
    (wordPhase w (red v) : ZMod 8) = potential ((wordMat w).1 *ᵥ v) - potential v := by
  induction w with
  | nil => simp [wordPhase, wordMat]
  | cons m w ih =>
    have h := potential_move m ((wordMat w).1 *ᵥ v) (by rw [red_mulVec]; exact act_ne_zero _ hv)
    rw [red_mulVec, mulVec_mulVec, ← coe_mul] at h
    rw [wordPhase, wordMat, h, Int.cast_add, ih]
    ring

/-- The lift of a sector with coordinates in `{0, 1}`. -/
def lift (s : Sector) : Fin 2 → ℤ := fun i => (s i).val

theorem red_lift (s : Sector) : red (lift s) = s := by
  funext i; simp [red, lift]

/-- Two words for the same twist have phases that differ by a multiple of half a turn. -/
theorem wordPhase_congr {w w' : List Move} (h : wordMat w = wordMat w') (s : Sector) :
    (8 : ℤ) ∣ wordPhase w s - wordPhase w' s := by
  by_cases hs : s = 0
  · simp [hs, wordPhase_zero]
  · have hs' : red (lift s) ≠ 0 := by rwa [red_lift]
    have h1 := wordPhase_eq_potential w _ hs'
    have h2 := wordPhase_eq_potential w' _ hs'
    rw [red_lift] at h1 h2
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).1
    push_cast
    rw [h1, h2, h, sub_self]

private lemma pot8_fixed : ∀ a c a' c' : ZMod 8, ¬ (π₂ a = 0 ∧ π₂ c = 0) → π₂ a' = π₂ a →
    π₂ c' = π₂ c → π₄ (pot8 a' c' - pot8 a c) = π₄ (a * c' - c * a') := by decide +kernel

/-- On a fixed nonzero sector the phase is `⟨v, A v⟩` modulo 4 (a quarter of a turn). -/
theorem four_dvd_wordPhase_sub_symp (w : List Move) (v : Fin 2 → ℤ) (hv : red v ≠ 0)
    (hfix : act (wordMat w) (red v) = red v) :
    (4 : ℤ) ∣ wordPhase w (red v) - symp v ((wordMat w).1 *ᵥ v) := by
  have h := congrArg π₄ (wordPhase_eq_potential w v hv)
  have hf := hfix
  rw [← red_mulVec, funext_iff, Fin.forall_fin_two, red_apply, red_apply, red_apply,
    red_apply] at hf
  rw [Ne, red_eq_zero_iff] at hv
  rw [potential, potential, pot8_fixed _ _ _ _ hv hf.1 hf.2] at h
  simp only [map_sub, map_mul, map_intCast] at h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1
  rw [symp]
  push_cast
  rw [h]
  ring

/-! ## §3. The linking form -/

/-- The subgroup `(B − 1)ℤ²`. -/
def relations (B : SL2) : Submodule ℤ (Fin 2 → ℤ) := LinearMap.range (B.1 - 1).mulVecLin

/-- `ℤ²/(B − 1)ℤ²`, the image of the fibre in the first homology of the bundle with monodromy `B`. -/
abbrev FibreH1 (B : SL2) := (Fin 2 → ℤ) ⧸ relations B

/-- Numerator of the linking form: `⟨adj(B − 1) x, y⟩`. -/
def linkNum (B : SL2) : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => symp ((B.1 - 1).adjugate *ᵥ x) y)
    (fun x x' y => by simp only [symp, mulVec_add, Pi.add_apply]; ring)
    (fun c x y => by simp only [symp, mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by simp only [symp, Pi.add_apply]; ring)
    (fun c x y => by simp only [symp, Pi.smul_apply, smul_eq_mul]; ring)

theorem linkNum_apply (B : SL2) (x y : Fin 2 → ℤ) :
    linkNum B x y = ((B.1 1 1 - 1) * x 0 - B.1 0 1 * x 1) * y 1
      - (-(B.1 1 0) * x 0 + (B.1 0 0 - 1) * x 1) * y 0 := by
  simp only [linkNum, LinearMap.mk₂_apply, symp, adjugate_fin_two, mulVec, dotProduct,
    Fin.sum_univ_two]
  simp [-mul_eq_mul_right_iff]
  ring

/-- `det(B − 1)`. -/
def seamDet (B : SL2) : ℤ := (B.1 - 1).det

theorem det_sub_one (B : SL2) : seamDet B = 2 - B.1.trace := by
  have h := B.2
  rw [seamDet, det_fin_two]
  rw [det_fin_two] at h
  simp [trace_fin_two]
  linarith

theorem linkNum_relation_left (B : SL2) (z y : Fin 2 → ℤ) :
    linkNum B ((B.1 - 1) *ᵥ z) y = seamDet B * symp z y := by
  rw [linkNum_apply, seamDet, det_fin_two, symp]
  simp [mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem linkNum_relation_right (B : SL2) (x z : Fin 2 → ℤ) :
    linkNum B x ((B.1 - 1) *ᵥ z) = seamDet B * (- symp x (B.1 *ᵥ z)) := by
  have h := B.2
  rw [det_fin_two] at h
  rw [linkNum_apply, det_sub_one, trace_fin_two, symp]
  simp [mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (x 1 * z 0 - x 0 * z 1) * h

theorem linkNum_sub_swap (B : SL2) (x y : Fin 2 → ℤ) :
    linkNum B x y - linkNum B y x = seamDet B * (- symp x y) := by
  rw [linkNum_apply, linkNum_apply, det_sub_one, trace_fin_two, symp]
  ring

/-- Division by `det(B − 1)`, with values in `ℚ/ℤ`. -/
def divDet (B : SL2) : ℤ →ₗ[ℤ] AddCircle (1 : ℚ) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun n => (((n : ℚ) / (seamDet B : ℚ) : ℚ) : AddCircle (1 : ℚ))
      map_zero' := by simp
      map_add' := fun m n => by push_cast; rw [add_div, AddCircle.coe_add] }

theorem divDet_apply (B : SL2) (n : ℤ) :
    divDet B n = (((n : ℚ) / (seamDet B : ℚ) : ℚ) : AddCircle (1 : ℚ)) := rfl

theorem divDet_det_mul (B : SL2) (n : ℤ) : divDet B (seamDet B * n) = 0 := by
  rw [divDet_apply, AddCircle.coe_eq_zero_iff]
  by_cases h : (seamDet B : ℚ) = 0
  · exact ⟨0, by rw [h]; simp⟩
  · exact ⟨n, by push_cast; simp only [zsmul_eq_mul, mul_one]; field_simp⟩

/-- The linking form on representatives. -/
def preLink (B : SL2) : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] AddCircle (1 : ℚ) :=
  (linkNum B).compr₂ (divDet B)

/-- **The linking form** `(x, y) ↦ ⟨(B − 1)⁻¹ x, y⟩ mod 1` on `ℤ²/(B − 1)ℤ²` (`linkingForm_cls`). When
`det(B − 1) = 0` it is zero by the convention `n / 0 = 0`; the rule below assumes `tr A ≠ 2`. -/
def linkingForm (B : SL2) : FibreH1 B →ₗ[ℤ] FibreH1 B →ₗ[ℤ] AddCircle (1 : ℚ) :=
  (relations B).liftQ
    ((relations B).liftQ (preLink B).flip (by
      rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.flip_apply, preLink, LinearMap.compr₂_apply, mulVecLin_apply,
        linkNum_relation_right, divDet_det_mul, LinearMap.zero_apply])).flip (by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun y => ?_
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      simp only [LinearMap.flip_apply, Submodule.liftQ_apply, preLink, LinearMap.compr₂_apply,
        mulVecLin_apply, linkNum_relation_left, divDet_det_mul, LinearMap.zero_apply])

/-- The class of an integer vector. -/
def cls (B : SL2) (x : Fin 2 → ℤ) : FibreH1 B := Submodule.Quotient.mk x

theorem linkingForm_cls (B : SL2) (x y : Fin 2 → ℤ) :
    linkingForm B (cls B x) (cls B y)
      = (((linkNum B x y : ℚ) / (seamDet B : ℚ) : ℚ) : AddCircle (1 : ℚ)) := rfl

theorem linkingForm_symm (B : SL2) (ξ η : FibreH1 B) :
    linkingForm B ξ η = linkingForm B η ξ := by
  induction ξ using Submodule.Quotient.induction_on with
  | H x =>
  induction η using Submodule.Quotient.induction_on with
  | H y =>
    change divDet B (linkNum B x y) = divDet B (linkNum B y x)
    rw [← sub_eq_zero, ← map_sub, linkNum_sub_swap, divDet_det_mul]

/-- For `tr B ≠ 2` only the zero class links trivially with everything. -/
theorem linkingForm_nondegenerate (B : SL2) (hB : B.1.trace ≠ 2) (ξ : FibreH1 B)
    (h : ∀ η, linkingForm B ξ η = 0) : ξ = 0 := by
  have hD : seamDet B ≠ 0 := by rw [det_sub_one]; omega
  have hDQ : (seamDet B : ℚ) ≠ 0 := by exact_mod_cast hD
  induction ξ using Submodule.Quotient.induction_on with
  | H x =>
  have key : ∀ y, ∃ n : ℤ, linkNum B x y = seamDet B * n := by
    intro y
    have h1 : linkingForm B (cls B x) (cls B y) = 0 := h _
    rw [linkingForm_cls, AddCircle.coe_eq_zero_iff] at h1
    obtain ⟨n, hn⟩ := h1
    refine ⟨n, ?_⟩
    rw [eq_div_iff hDQ] at hn
    have : ((n * seamDet B : ℤ) : ℚ) = (linkNum B x y : ℤ) := by push_cast; simpa using hn
    rw [mul_comm]; exact_mod_cast this.symm
  obtain ⟨p, hp⟩ := key ![0, 1]
  obtain ⟨q, hq⟩ := key ![1, 0]
  rw [linkNum_apply] at hp hq
  simp at hp hq
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨![p, -q], ?_⟩
  have h0 : seamDet B = _ := det_fin_two (B.1 - 1)
  simp at h0
  funext i
  apply mul_left_cancel₀ hD
  fin_cases i
  · rw [mulVecLin_apply]
    simp only [mulVec, dotProduct, Fin.sum_univ_two]
    simp [-mul_eq_mul_left_iff]
    linear_combination (-(B.1 0 0 - 1)) * hp + (B.1 0 1) * hq - x 0 * h0
  · rw [mulVecLin_apply]
    simp only [mulVec, dotProduct, Fin.sum_univ_two]
    simp [-mul_eq_mul_left_iff]
    linear_combination (-(B.1 1 0)) * hp + (B.1 1 1 - 1) * hq - x 1 * h0

/-! ## §4. The class dual to a sector -/

/-- `b/2` in `ℚ/ℤ` for `b ∈ ℤ/2`. -/
def halfVal (b : ZMod 2) : AddCircle (1 : ℚ) := (((b.val : ℚ) / 2 : ℚ) : AddCircle (1 : ℚ))

theorem halfVal_zero : halfVal 0 = 0 := by simp [halfVal]

theorem halfVal_one_ne_zero : halfVal 1 ≠ 0 := by
  rw [halfVal, Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨n, hn⟩
  have h1 : (n : ℚ) = 1 / 2 := by simpa [ZMod.val_one] using hn
  have h2 : ((2 * n : ℤ) : ℚ) = (1 : ℤ) := by push_cast; rw [h1]; norm_num
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

theorem halfVal_intCast (n : ℤ) :
    halfVal (n : ZMod 2) = (((n : ℚ) / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [halfVal, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  obtain ⟨k, hk⟩ : (2 : ℤ) ∣ ((n : ZMod 2).val : ℤ) - n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
    push_cast
    simp
  refine ⟨k, ?_⟩
  have : (((n : ZMod 2).val : ℤ) : ℚ) - n = 2 * k := by exact_mod_cast hk
  push_cast at this
  simp only [zsmul_eq_mul, mul_one]
  linarith

/-- `ξ` is dual to `s`: linking with `ξ` is half the pairing with `s`. -/
def IsDual (B : SL2) (s : Sector) (ξ : FibreH1 B) : Prop :=
  ∀ y : Fin 2 → ℤ, linkingForm B ξ (cls B y) = halfVal (s ⬝ᵥ red y)

private lemma fixed_parity : ∀ a b c d p q : ZMod 2, a * d - b * c = 1 → a * p + b * q = p →
    c * p + d * q = q → (a - 1) * q - c * p = 0 ∧ b * q - (d - 1) * p = 0 := by decide

/-- A fixed sector has a dual class, with an explicit representative `x` satisfying
`2 (v · x) = −⟨v, A v⟩`. -/
theorem exists_explicit_dual (A : SL2) (s : Sector) (hfix : act A s = s) (hA : A.1.trace ≠ 2) :
    ∃ x : Fin 2 → ℤ, IsDual A.transpose s (cls _ x) ∧
      2 * (lift s ⬝ᵥ x) = - symp (lift s) (A.1 *ᵥ lift s) := by
  set v := lift s with hv
  have hdet := A.2
  rw [det_fin_two] at hdet
  have hf : (A.1 0 0 : ZMod 2) * s 0 + (A.1 0 1 : ZMod 2) * s 1 = s 0 ∧
      (A.1 1 0 : ZMod 2) * s 0 + (A.1 1 1 : ZMod 2) * s 1 = s 1 := by
    have h := hfix
    rw [funext_iff, Fin.forall_fin_two] at h
    simpa [act, mulVec, dotProduct, Fin.sum_univ_two] using h
  have hs : ∀ i, ((v i : ℤ) : ZMod 2) = s i := fun i => congrFun (red_lift s) i
  obtain ⟨e1, e2⟩ := fixed_parity _ _ _ _ _ _ (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 2) hdet)
    hf.1 hf.2
  obtain ⟨x0, hx0⟩ : (2 : ℤ) ∣ (A.1 0 0 - 1) * v 1 - A.1 1 0 * v 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
    push_cast; rw [hs, hs]; exact e1
  obtain ⟨x1, hx1⟩ : (2 : ℤ) ∣ A.1 0 1 * v 1 - (A.1 1 1 - 1) * v 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
    push_cast; rw [hs, hs]; exact e2
  refine ⟨![x0, x1], fun y => ?_, ?_⟩
  · have hD : (seamDet A.transpose : ℚ) ≠ 0 := by
      have : seamDet A.transpose ≠ 0 := by
        rw [det_sub_one, show A.transpose.1.trace = A.1.trace from trace_transpose _]; omega
      exact_mod_cast this
    have hnum : 2 * linkNum A.transpose ![x0, x1] y = seamDet A.transpose * (v ⬝ᵥ y) := by
      have hx : (2 : ℤ) • ![x0, x1] = (A.transpose.1 - 1) *ᵥ ![v 1, - v 0] := by
        funext i
        fin_cases i
        · simp [mulVec, dotProduct, Fin.sum_univ_two, SpecialLinearGroup.transpose]
          linarith
        · simp [mulVec, dotProduct, Fin.sum_univ_two, SpecialLinearGroup.transpose]
          linarith
      have h1 := linkNum_relation_left A.transpose ![v 1, - v 0] y
      rw [← hx, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
      rw [h1]
      simp [symp, dotProduct, Fin.sum_univ_two]
      left; ring
    have hred : s ⬝ᵥ red y = ((v ⬝ᵥ y : ℤ) : ZMod 2) := by
      simp [dotProduct, Fin.sum_univ_two, red, hs]
    rw [linkingForm_cls, hred, halfVal_intCast]
    congr 1
    have hq : (2 : ℚ) * (linkNum A.transpose ![x0, x1] y : ℤ)
        = (seamDet A.transpose : ℤ) * ((v ⬝ᵥ y : ℤ) : ℚ) := by exact_mod_cast hnum
    rw [div_eq_div_iff hD (by norm_num)]
    linarith
  · simp [symp, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-(v 0)) * hx0 - v 1 * hx1

theorem trace_transpose' (A : SL2) : A.transpose.1.trace = A.1.trace := trace_transpose _

theorem isDual_unique {B : SL2} (hB : B.1.trace ≠ 2) {s : Sector} {ξ η : FibreH1 B}
    (hξ : IsDual B s ξ) (hη : IsDual B s η) : ξ = η := by
  rw [← sub_eq_zero]
  refine linkingForm_nondegenerate B hB _ fun ζ => ?_
  induction ζ using Submodule.Quotient.induction_on with
  | H y =>
    have h1 := hξ y
    have h2 := hη y
    rw [cls] at h1 h2
    rw [map_sub, LinearMap.sub_apply, h1, h2, sub_self]

/-- **A fixed sector has exactly one dual class** in the bundle with monodromy `Aᵀ`. -/
theorem existsUnique_dual (A : SL2) (s : Sector) (hfix : act A s = s) (hA : A.1.trace ≠ 2) :
    ∃! ξ : FibreH1 A.transpose, IsDual A.transpose s ξ := by
  obtain ⟨x, hx, -⟩ := exists_explicit_dual A s hfix hA
  exact ⟨_, hx, fun η hη => isDual_unique (by rwa [trace_transpose']) hη hx⟩

/-- The dual class is killed by 2. -/
theorem IsDual.two_smul {B : SL2} (hB : B.1.trace ≠ 2) {s : Sector} {ξ : FibreH1 B}
    (hξ : IsDual B s ξ) : (2 : ℤ) • ξ = 0 := by
  refine linkingForm_nondegenerate B hB _ fun ζ => ?_
  induction ζ using Submodule.Quotient.induction_on with
  | H y =>
    have h1 := hξ y
    rw [cls] at h1
    rw [map_smul, LinearMap.smul_apply, h1, halfVal, ← AddCircle.coe_zsmul,
      AddCircle.coe_eq_zero_iff]
    exact ⟨((s ⬝ᵥ red y).val : ℤ), by simp; ring⟩

/-- The dual class of a nonzero sector is nonzero. -/
theorem IsDual.ne_zero {B : SL2} {s : Sector} (hs : s ≠ 0) {ξ : FibreH1 B}
    (hξ : IsDual B s ξ) : ξ ≠ 0 := by
  rintro rfl
  apply hs
  have key : ∀ y, s ⬝ᵥ red y = 0 := fun y => by
    have h := hξ y
    rw [map_zero, LinearMap.zero_apply] at h
    generalize s ⬝ᵥ red y = b at h
    fin_cases b
    · rfl
    · exact absurd h.symm halfVal_one_ne_zero
  funext i
  fin_cases i
  · simpa [dotProduct, Fin.sum_univ_two, red] using key ![1, 0]
  · simpa [dotProduct, Fin.sum_univ_two, red] using key ![0, 1]

/-! ## §5. The rule -/

/-- The self-linking of the dual class is `⟨v, A v⟩/4` modulo 1. -/
theorem self_link_eq (A : SL2) (s : Sector) (hfix : act A s = s) (hA : A.1.trace ≠ 2)
    {ξ : FibreH1 A.transpose} (hξ : IsDual A.transpose s ξ) :
    ∃ n : ℤ, symp (lift s) (A.1 *ᵥ lift s) = 2 * n ∧ linkingForm _ ξ ξ = halfVal (n : ZMod 2) := by
  obtain ⟨x, hx, hn⟩ := exists_explicit_dual A s hfix hA
  obtain rfl := isDual_unique (by rwa [trace_transpose']) hξ hx
  refine ⟨-(lift s ⬝ᵥ x), by linarith, ?_⟩
  rw [hx x]
  congr 1
  have hs : ∀ i, ((lift s i : ℤ) : ZMod 2) = s i := fun i => congrFun (red_lift s) i
  simp only [dotProduct, Fin.sum_univ_two, red]
  push_cast
  rw [hs, hs, ZMod.neg_eq_self_mod_two]

/-- **The rule, sharp form.** On a fixed sector the phase is an integer number `k` of eighths of a
turn, and the self-linking of the dual class is `k/2` modulo 1. -/
theorem wordPhase_rule (w : List Move) (s : Sector) (hfix : act (wordMat w) s = s)
    (htr : (wordMat w).1.trace ≠ 2) (ξ : FibreH1 (wordMat w).transpose)
    (hξ : IsDual (wordMat w).transpose s ξ) :
    ∃ k : ℤ, wordPhase w s = 2 * k ∧ linkingForm _ ξ ξ = halfVal (k : ZMod 2) := by
  by_cases hs : s = 0
  · subst hs
    refine ⟨0, by simp [wordPhase_zero], ?_⟩
    have h0 : IsDual (wordMat w).transpose 0 0 := fun y => by simp [halfVal_zero]
    rw [isDual_unique (by rwa [trace_transpose']) hξ h0]
    simp [halfVal_zero]
  · obtain ⟨n, hn, hl⟩ := self_link_eq _ s hfix htr hξ
    have h4 := four_dvd_wordPhase_sub_symp w (lift s) (by rwa [red_lift]) (by rwa [red_lift])
    rw [red_lift, hn] at h4
    obtain ⟨m, hm⟩ := h4
    refine ⟨n + 2 * m, by linarith, ?_⟩
    rw [hl]
    congr 1
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]

/-- **The rule.** On a fixed sector the phase is an odd number of eighths of a turn exactly when
the dual class has self-linking `1/2`. -/
theorem oddEighth_iff (w : List Move) (s : Sector) (hfix : act (wordMat w) s = s)
    (htr : (wordMat w).1.trace ≠ 2) (ξ : FibreH1 (wordMat w).transpose)
    (hξ : IsDual (wordMat w).transpose s ξ) :
    (∃ k : ℤ, Odd k ∧ wordPhase w s = 2 * k) ↔
      linkingForm _ ξ ξ = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨k, hk, hl⟩ := wordPhase_rule w s hfix htr ξ hξ
  have h1 : halfVal 1 = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by simp [halfVal, ZMod.val_one]
  rw [hl, ← h1]
  constructor
  · rintro ⟨j, hj, hj'⟩
    obtain rfl : j = k := by omega
    rw [(ZMod.intCast_eq_one_iff_odd).2 hj]
  · intro h
    refine ⟨k, ?_, hk⟩
    by_contra hodd
    rw [(ZMod.intCast_eq_zero_iff_even).2 (Int.not_odd_iff_even.1 hodd), halfVal_zero] at h
    exact halfVal_one_ne_zero h.symm

open BrownPumpGate RossSelinger in
/-- **The linking form decides the gate.** On the qubit spanned by the periodic sector and `s` a
relative phase of `k` eighths is the gate `T^k`, and `T^k X T^{−k}` is a phase times a Pauli matrix exactly when the self-linking
vanishes. -/
theorem seamGate_phasePauli_iff (w : List Move) (s : Sector) (hfix : act (wordMat w) s = s)
    (htr : (wordMat w).1.trace ≠ 2) (ξ : FibreH1 (wordMat w).transpose)
    (hξ : IsDual (wordMat w).transpose s ξ) :
    ∃ k : ℤ, wordPhase w s = 2 * k ∧
      (IsPhasePauli (tPow (k : ZMod 8) * CliffordTGate.gateMatrix .X * tPow (-(k : ZMod 8)))
        ↔ linkingForm _ ξ ξ = 0) := by
  obtain ⟨k, hk, hl⟩ := wordPhase_rule w s hfix htr ξ hξ
  refine ⟨k, hk, ?_⟩
  rw [tPow_conj_X_isPhasePauli_iff, hl, ZMod.natCast_val,
    ZMod.cast_intCast (by decide : 2 ∣ 8)]
  constructor
  · intro h
    rw [h, halfVal_zero]
  · intro h
    rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (k : ZMod 2) with h0 | h1
    · exact h0
    · exact absurd (h1 ▸ h) halfVal_one_ne_zero

open BrownPumpGate RossSelinger Brown in
/-- If the surface form of a pump has the self-pairing of the dual class, conjugating `X` by the
pump gate and by the seam gate gives a Pauli matrix (up to a phase) in the same cases. The equality
of the two pairings is a hypothesis; for a dual surface in the bundle it is a statement of topology.
-/
theorem seamGate_iff_pump {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Z4Quadratic ι}
    {r : ZMod 2 →+ (ι → ZMod 2)} {f : ZMod 2 → ZMod 8} (h : IsPumpAlong Q r 1 f)
    (w : List Move) (s : Sector) (hfix : act (wordMat w) s = s)
    (htr : (wordMat w).1.trace ≠ 2) (ξ : FibreH1 (wordMat w).transpose)
    (hξ : IsDual (wordMat w).transpose s ξ)
    (hpair : linkingForm _ ξ ξ = halfVal (Q.B (r 1) (r 1))) :
    ∃ k : ℤ, wordPhase w s = 2 * k ∧
      (IsPhasePauli (tPow (k : ZMod 8) * CliffordTGate.gateMatrix .X * tPow (-(k : ZMod 8)))
        ↔ IsPhasePauli
          (diag1 (f 0) (f 1) * CliffordTGate.gateMatrix .X * diag1 (-f 0) (-f 1))) := by
  obtain ⟨k, hk, hl⟩ := seamGate_phasePauli_iff w s hfix htr ξ hξ
  refine ⟨k, hk, ?_⟩
  rw [hl, hpair, pump_one_qubit_phasePauli_iff h]
  constructor
  · intro h0
    rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (Q.B (r 1) (r 1)) with h1 | h1
    · exact h1
    · exact absurd (h1 ▸ h0) halfVal_one_ne_zero
  · intro h0
    rw [h0, halfVal_zero]

/-! ## §6. Families -/

/-- The word for `[[n,−1],[1,0]]`: a quarter turn, then `n` shears. -/
def companionWord (n : ℕ) : List Move := List.replicate n .shear ++ [.quarter]

theorem companionWord_mat (n : ℕ) : (wordMat (companionWord n)).1 = !![(n : ℤ), -1; 1, 0] := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [companionWord, List.replicate_succ, List.cons_append, wordMat, coe_mul]
    rw [companionWord] at ih
    rw [ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Move.mat, Matrix.mul_apply, Fin.sum_univ_two]

/-- The twist `[[2m,−1],[1,0]]` fixes the sector `(1,1)` and gives it `m − 1` eighths of a turn. -/
theorem companionWord_phase (m : ℕ) :
    act (wordMat (companionWord (2 * m))) ![1, 1] = ![1, 1] ∧
      wordPhase (companionWord (2 * m)) ![1, 1] = 2 * ((m : ℤ) - 1) := by
  have h1 : ∀ n : ℕ, act (wordMat (companionWord n)) ![1, 1] = ![(n : ZMod 2) + 1, 1] := by
    intro n
    rw [act, companionWord_mat]
    funext i
    fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨by rw [h1]; simp [show (2 : ZMod 2) = 0 from rfl], ?_⟩
  have h2 : ∀ n : ℕ, wordPhase (companionWord n) ![1, 1] = (n : ℤ) - 2 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      have h := h1 n
      rw [companionWord] at ih h
      rw [companionWord, List.replicate_succ, List.cons_append, wordPhase, ih, h]
      simp [Move.phase]
      ring
  rw [h2]; push_cast; ring

/-- A word for the hyperbolic twist `[[5,2],[2,1]]`. -/
def traceSixWord : List Move := [.shear, .shear, .quarter, .shearInv, .shearInv, .quarterInv]

theorem traceSixWord_mat : (wordMat traceSixWord).1 = !![5, 2; 2, 1] := by decide

/-- It fixes every sector, with phases `+1`, `−1`, `0` eighths on `(0,1)`, `(1,0)`, `(1,1)`. -/
theorem traceSixWord_phase : (∀ s, act (wordMat traceSixWord) s = s) ∧
    wordPhase traceSixWord ![0, 1] = 2 ∧ wordPhase traceSixWord ![1, 0] = -2 ∧
    wordPhase traceSixWord ![1, 1] = 0 := by decide

/-- The gate exponent of a word in sector `s`, in eighths of a turn. It is exact on fixed sectors,
where the phase is even (`wordPhase_rule`, for trace different from 2). -/
def seamExponent (w : List Move) (s : Sector) : ZMod 8 := ((wordPhase w s / 2 : ℤ) : ZMod 8)

open BrownPumpGate RossSelinger Gate2 in
/-- With the first qubit labelled by `s 0` and the second by `s 1`, the hyperbolic twist
`[[5,2],[2,1]]` gives `T† ⊗ T`. Phases are sector minus periodic; issue #573 lists the two qubits in
the other order (`T ⊗ T†`). -/
theorem traceSixWord_gate :
    diag2 (fun p => seamExponent traceSixWord ![p.1, p.2])
      = embedFst (tPow (-1)) * embedSnd (tPow 1) := by
  have h := diag2_factor (fun p => seamExponent traceSixWord ![p.1, p.2]) 0 (-1) 1 0
    (by decide) (by decide) (by decide) (by decide)
  rw [h]
  decide +kernel

end SKEFTHawking.TorusBundlePump
