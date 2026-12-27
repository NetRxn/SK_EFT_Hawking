/-
# The Brown invariant of a dual surface decides the diagonal gate of a fermionic pump

Barkeshli–Hsin–Kobayashi (arXiv:2311.05674) derive, in field theory, the logical gate obtained by
sweeping a `p+ip` layer through a three-dimensional `ℤ₂` gauge code with a fermionic charge. The
gate `V` is diagonal on the gauge-field basis `|a⟩`, `a ∈ H¹(M;ℤ/2)`, and is fixed up to a phase by
its commutators with the logical `X` operators (their eq. 87): `X_k V† X_k V = W_K(Σ_k)`, where
`W_K(Σ_k)` is the Kitaev-chain operator on the surface `Σ_k` dual to the `k`-th class, whose
eigenvalue on `|a⟩` is `exp(2πi/8 · ABK(Σ_k, a))` — the Arf–Brown–Kervaire invariant of `Σ_k` with
the pin⁻ structure the gauge field induces (their eq. 77, 83, 84). The resulting formula is their
eq. 26, `V = ∏ CCZ^{∫σⱼσₖσₗ} · (CS†)^{∫σⱼσₖσₖ} · T^{∫σⱼσⱼσⱼ}`, written in their eq. 88 for the
single-fermion factor as `∏ CCZ · CS · T†` with the same exponents. Hsin (arXiv:2611.09538,
Prop. 4.24) takes that formula as input for an explicit lattice pump and reads the gate from the
linking form on the 2-torsion of `H₁(M;ℤ)`.

This module proves the finite algebra behind that derivation, on the `ZMod 4`-quadratic forms of
`BrownInvariant` and the Clifford+T matrices of `FKLW/RossSelinger`. A phase function
`f : A → ZMod 8` is a **pump along `e`** for a surface form `Q` and a restriction map
`r : A →+ H₁(Σ;ℤ/2)` when `f a − f (a + e) = β(Q.shift (r a))` for every `a` (`IsPumpAlong`; the
abstract form of eq. 87 with eq. 84). From that single relation and `brown_shift`:

* `IsPumpAlong.step` — the derivative of `f` along `e` is `−β(Q) + 2·q(r a)`: a constant plus twice
  a `ZMod 4`-quadratic function. `second_diff` and `third_diff` read off the next two layers,
  `2·q(r d) + 4·B(r a, r d)` and the constant `4·B(r d', r d)`. So the `T`, `CS` and `CCZ`
  exponents are `−β(Q) ∈ ZMod 8`, `q(r d) ∈ ZMod 4` and `B(r d', r d) ∈ ZMod 2`. The first two
  refine the triple products of eq. 26 and reduce to them mod 2 (`β ≡ B(r e, r e)`,
  `q(r d) ≡ B(r d, r d)`); the remainder is a power of `S` for the `T` exponent and of
  `CZ = CS²` for the `CS` exponent.
* `IsPumpAlong.two_mul_brown`, `IsPumpAlong.B_eq_self` — a pump can exist only if
  `2β(Q) = 2·q(r e)` and `B(r a, r e) = B(r a, r a)` for every `a`: on the image of `r`, the class
  `r e` must be characteristic. The characteristic class `v` (`B(v,x) = B(x,x)`) satisfies both:
  `brown_val_four_of_characteristic` is the
  `ZMod 4` analogue of van der Blij's lemma, `β(Q) ≡ q(v) (mod 4)`, and
  `B_self_of_characteristic` its mod-2 shadow `B(v,v) ≡ rank (mod 2)`.
* One qubit (`pump_one_qubit`, `pump_one_qubit_T_of_selfPairing`, `pump_one_qubit_phasePauli_iff`):
  the gate is `T^{−β(Q)}` up to a phase. When the self-pairing `B(r 1, r 1)` is `1` it is `T` times
  a power of `S`, and conjugating `X` by it is a phase times a Pauli matrix exactly when the
  self-pairing is `0`. `exists_pump_one_qubit` shows a pump exists for every surface form.
* Two qubits (`pump_two_qubit`, `pump_two_qubit_CS_of_hyperbolic`): the gate is
  `T₁^{−β₁} T₂^{−β₂} CS^{q₂(r₂ e₁)}` up to a phase, the `CS` exponent is symmetric
  (`pump_two_qubit_symm`), and for hyperbolic self-pairing data (`0` on the diagonal, `1` off it)
  it is `CS` or `CS†` times powers of `S` on each qubit.
* `chainGate_one` — the Brown invariants over the enhancement torsor themselves form the table of
  a *second-level* gate, `ω^β · S^{−q(w)}`. The eighth-root (`T`) content appears only one step
  down, in the pump whose derivative that table is.

Instances: the `ℝP²` form (self-pairing `1`, the case `ℤ/2` with self-linking `1/2`) gives `T†`, and
its other enhancement gives `T` (`rp2_pump`, `rp2_shift_pump`); two rank-two forms with
hyperbolic cross data give exactly `CS` at `kleinBase`, one of the two enhancements with `β = 0`
(`kleinBase_pump_gate`), and `(S† ⊗ S†)·CS` at the one with `β = 2` (`klein_pump_gate`). These are
abstract data with the self-pairings of the hyperbolic linking form on `(ℤ/2)²`; no 3-manifold is
exhibited for them.

Scope. This is finite algebra about the invariant and the diagonal matrix it determines. It does
not construct a pump on a code, does not prove that a fault-tolerant gate exists, and does not
prove the geometric identifications it is modelled on: that the Kitaev-chain eigenvalue is the
Brown invariant of the induced pin⁻ structure, that the restriction of the dual class to its own
surface is the characteristic class, that `B(r d, r d)` is the triple product `∫σ_k σ_d σ_d`,
the linking form on 2-torsion, and which enhancement the reference spin structure induces (the
paper normalizes the chain eigenvalue at `a = 0`, text before eq. 75; here every enhancement is
allowed, which changes the gate by powers of `S` on each qubit and by `CZ`). Those are taken from
the cited papers. Signs follow this project's Brown-invariant convention (`brown_shift`) and land on
the eq. 88 form (`T†`, `CS`); eq. 26 has the inverse factors (`T`, `CS†`), which corresponds to the
opposite chirality, and Prop. 4.24 covers both signs, `T^{±1}` up to logical Clifford gates. Only
exponents are derived for `CCZ`; no three-qubit matrix is built.
That `CS` is not a Clifford gate is not proved here.

Kernel-pure (`{propext, Classical.choice, Quot.sound}`); no `sorry`, `native_decide`,
`maxHeartbeats` or axiom.
-/
import Mathlib
import SKEFTHawking.PinEnhancementTorsor
import SKEFTHawking.FKLW.RossSelinger.Gate2Control

set_option autoImplicit false

namespace SKEFTHawking.BrownPumpGate

open SKEFTHawking.Brown SKEFTHawking.Brown.Z4Quadratic
open SKEFTHawking.RossSelinger SKEFTHawking.RossSelinger.Gate2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## §1. The characteristic class and the mod-4 van der Blij congruence -/

/-- `v` is the characteristic (Wu) class of the polar form: `B(v, x) = B(x, x)` for all `x`. On a
closed surface this is the Poincaré dual of `w₁`. -/
def IsCharacteristic (Q : Z4Quadratic ι) (v : ι → ZMod 2) : Prop := ∀ x, Q.B v x = Q.B x x

/-- Shifting an enhancement by the characteristic class negates it: `q + 2·B(v,·) = q + 2q = −q`. -/
theorem shift_eq_neg (Q : Z4Quadratic ι) {v : ι → ZMod 2} (hv : IsCharacteristic Q v) :
    Q.shift v = Q.neg :=
  Z4Quadratic.ext (funext fun x => by
    rw [shift_q, hv x, Q.embed2_B_self x]
    show Q.q x + 2 * Q.q x = -(Q.q x)
    generalize Q.q x = a
    revert a; decide)

/-- The Brown invariant of the characteristic shift is the negative. -/
theorem brown_shift_characteristic (Q : Z4Quadratic ι) {v : ι → ZMod 2}
    (hv : IsCharacteristic Q v) : (Q.shift v).brown = -Q.brown := by
  rw [shift_eq_neg Q hv, brown_neg]

/-- `2β(Q) = 2·q(v)` in `ZMod 8` for the characteristic class `v`. -/
theorem two_mul_brown_of_characteristic (Q : Z4Quadratic ι) {v : ι → ZMod 2}
    (hv : IsCharacteristic Q v) : 2 * Q.brown = 2 * ((Q.q v).val : ZMod 8) := by
  have h := Q.brown_shift v
  rw [brown_shift_characteristic Q hv] at h
  linear_combination (-1 : ZMod 8) * h

private lemma val_four_of_two_mul : ∀ (b : ZMod 8) (x : ZMod 4),
    2 * b = 2 * (x.val : ZMod 8) → (b.val : ZMod 4) = x := by decide

/-- **Mod-4 van der Blij congruence.** The Brown invariant reduces mod 4 to the enhancement value
on the characteristic class: `β(Q) ≡ q(v) (mod 4)`. Falsifiable: on the `ℝP²` form `β = 1 = q(v)`,
and its other enhancement has `β = 7`, `q(v) = 3`. -/
theorem brown_val_four_of_characteristic (Q : Z4Quadratic ι) {v : ι → ZMod 2}
    (hv : IsCharacteristic Q v) : (Q.brown.val : ZMod 4) = Q.q v :=
  val_four_of_two_mul _ _ (two_mul_brown_of_characteristic Q hv)

private lemma val_two_of_embed2 : ∀ (a : ZMod 4) (b : ZMod 2),
    embed2 b = 2 * a → (a.val : ZMod 2) = b := by decide

/-- The enhancement value reduces mod 2 to the self-pairing: `q(x) ≡ B(x,x) (mod 2)`. -/
theorem q_val_two (Q : Z4Quadratic ι) (x : ι → ZMod 2) : ((Q.q x).val : ZMod 2) = Q.B x x :=
  val_two_of_embed2 _ _ (Q.embed2_B_self x)

private lemma val_two_brown_formula : ∀ (k : ZMod 4) (d : ZMod 8),
    ((2 * (k.val : ZMod 8) + d).val : ZMod 2) = (d.val : ZMod 2) := by decide

/-- The Brown invariant reduces mod 2 to the rank: `β(Q) ≡ dim (mod 2)`. -/
theorem brown_val_two (Q : Z4Quadratic ι) :
    (Q.brown.val : ZMod 2) = (Fintype.card ι : ZMod 2) := by
  unfold brown
  rw [val_two_brown_formula, ZMod.natCast_val, ZMod.cast_natCast (by decide : 2 ∣ 8)]

private lemma val_two_val_four : ∀ b : ZMod 8,
    (((b.val : ZMod 4)).val : ZMod 2) = (b.val : ZMod 2) := by decide

/-- The self-pairing of the characteristic class is the rank mod 2: `B(v,v) ≡ dim (mod 2)`. For a
closed surface this is `∫ w₁² ≡ χ (mod 2)`. -/
theorem B_self_of_characteristic (Q : Z4Quadratic ι) {v : ι → ZMod 2}
    (hv : IsCharacteristic Q v) : Q.B v v = (Fintype.card ι : ZMod 2) := by
  rw [← q_val_two, ← brown_val_four_of_characteristic Q hv, val_two_val_four, brown_val_two]

private lemma add_cross_cancel : ∀ a b c : ZMod 2, a + c + (c + b) = a + b := by decide

/-- The self-pairing `x ↦ B(x,x)` as an additive functional (additive because the cross terms
cancel in characteristic 2). -/
def selfPairing (Q : Z4Quadratic ι) : (ι → ZMod 2) →+ ZMod 2 where
  toFun x := Q.B x x
  map_zero' := Q.B_zero_left 0
  map_add' x y := by
    show Q.B (x + y) (x + y) = Q.B x x + Q.B y y
    rw [Q.B_add_left, Q.B_add_right, Q.B_add_right, Q.B_symm y x]
    exact add_cross_cancel _ _ _

/-- Every nondegenerate form has a characteristic class (the perfect pairing represents the
self-pairing functional). -/
theorem exists_characteristic (Q : Z4Quadratic ι) : ∃ v, IsCharacteristic Q v :=
  SKEFTHawking.PinTorsor.exists_B_eq Q (selfPairing Q)

/-! ## §2. The Kitaev-chain table and the pump relation -/

/-- The Kitaev-chain phase of a surface form at the enhancement shifted by `w`: the Brown invariant
over the enhancement torsor (`exp(2πi/8 · ABK(Σ, a))` in arXiv:2311.05674, eq. 84). -/
noncomputable def chainPhase (Q : Z4Quadratic ι) (w : ι → ZMod 2) : ZMod 8 := (Q.shift w).brown

/-- The chain table in closed form: `β(Q.shift w) = β(Q) − 2·q(w)` (`brown_shift`; eq. 83). -/
theorem chainPhase_eq (Q : Z4Quadratic ι) (w : ι → ZMod 2) :
    chainPhase Q w = Q.brown - 2 * ((Q.q w).val : ZMod 8) :=
  eq_sub_of_add_eq (Q.brown_shift w)

@[simp] theorem chainPhase_zero (Q : Z4Quadratic ι) : chainPhase Q 0 = Q.brown := by
  rw [chainPhase, shift_zero]

variable {A : Type*} [AddCommGroup A]

/-- **The pump relation** (arXiv:2311.05674, eq. 87 with eq. 84, in additive form). `f` is the
phase function of a diagonal gate `V|a⟩ = ω^{f a}|a⟩`, `e` the class whose logical `X` is
commuted past `V`, `Q` the form of the surface dual to `e`, and `r` the map sending a gauge class
to the class by which it shifts the pin⁻ structure of that surface. The relation says the
commutator `X_e V† X_e V` is the Kitaev-chain operator of the surface. -/
def IsPumpAlong (Q : Z4Quadratic ι) (r : A →+ (ι → ZMod 2)) (e : A) (f : A → ZMod 8) : Prop :=
  ∀ a, f a - f (a + e) = chainPhase Q (r a)

private lemma two_val_refine : ∀ (x y : ZMod 4) (c : ZMod 2),
    2 * ((x + y + embed2 c).val : ZMod 8)
      = 2 * (x.val : ZMod 8) + 2 * (y.val : ZMod 8) + 4 * (c.val : ZMod 8) := by decide

private lemma four_val_add : ∀ b c : ZMod 2,
    4 * ((b + c).val : ZMod 8) = 4 * (b.val : ZMod 8) + 4 * (c.val : ZMod 8) := by decide

private lemma four_val_inj : ∀ b c : ZMod 2,
    4 * (b.val : ZMod 8) = 4 * (c.val : ZMod 8) → b = c := by decide

private lemma four_val_of_embed2 : ∀ (x : ZMod 4) (b : ZMod 2),
    embed2 b = 2 * x → 4 * (x.val : ZMod 8) = 4 * (b.val : ZMod 8) := by decide

namespace IsPumpAlong

variable {Q : Z4Quadratic ι} {r : A →+ (ι → ZMod 2)} {e : A} {f : A → ZMod 8}

/-- First layer: the derivative of a pump along `e` is `−β(Q) + 2·q(r a)`. -/
theorem step (h : IsPumpAlong Q r e f) (a : A) :
    f (a + e) = f a - Q.brown + 2 * ((Q.q (r a)).val : ZMod 8) := by
  have h' := h a
  rw [chainPhase_eq] at h'
  linear_combination (-1 : ZMod 8) * h'

/-- The `T` exponent: `f e − f 0 = −β(Q)`. -/
theorem at_zero (h : IsPumpAlong Q r e f) : f e = f 0 - Q.brown := by
  have h' := h.step 0
  rw [zero_add, map_zero, Q.q_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero] at h'
  exact h'

/-- Second layer (the `CS` exponent): the mixed second difference of a pump is
`2·q(r d) + 4·B(r a, r d)`. -/
theorem second_diff (h : IsPumpAlong Q r e f) (a d : A) :
    f (a + d + e) - f (a + d) - (f (a + e) - f a)
      = 2 * ((Q.q (r d)).val : ZMod 8) + 4 * ((Q.B (r a) (r d)).val : ZMod 8) := by
  rw [h.step (a + d), h.step a, map_add, Q.refine', two_val_refine]
  ring

/-- Third layer (the `CCZ` exponent): the mixed third difference of a pump is the constant
`4·B(r d', r d)`. It does not depend on `a`, so every fourth difference through `e` vanishes. -/
theorem third_diff (h : IsPumpAlong Q r e f) (a d d' : A) :
    f (a + d' + d + e) - f (a + d' + d) - (f (a + d' + e) - f (a + d'))
        - (f (a + d + e) - f (a + d) - (f (a + e) - f a))
      = 4 * ((Q.B (r d') (r d)).val : ZMod 8) := by
  rw [h.second_diff (a + d') d, h.second_diff a d, map_add, Q.B_add_left, four_val_add]
  ring

/-- **Integrability.** If `e` has order two, a pump along `e` forces `2β(Q) = 2·q(r e)`: the class
`r e` must satisfy the mod-4 van der Blij congruence, as the characteristic class does. -/
theorem two_mul_brown (h : IsPumpAlong Q r e f) (he : e + e = 0) :
    2 * Q.brown = 2 * ((Q.q (r e)).val : ZMod 8) := by
  have h0 := h.at_zero
  have h1 := h.step e
  rw [he] at h1
  linear_combination h0 + h1

/-- **Integrability, second condition.** On the image of `r` the class `r e` is characteristic:
`B(r a, r e) = B(r a, r a)`. When `r` is surjective this is `IsCharacteristic Q (r e)`. -/
theorem B_eq_self (h : IsPumpAlong Q r e f) (he : e + e = 0) (a : A) :
    Q.B (r a) (r e) = Q.B (r a) (r a) := by
  apply four_val_inj
  have h1 := h.step a
  have h2 := h.step (a + e)
  have h3 := h.two_mul_brown he
  rw [add_assoc, he, add_zero, map_add, Q.refine', two_val_refine] at h2
  have h4 := four_val_of_embed2 _ _ (Q.embed2_B_self (r a))
  have h8 : (8 : ZMod 8) = 0 := by decide
  linear_combination (-1 : ZMod 8) * h2 - h1 + h3 - h4 - ((Q.B (r a) (r a)).val : ZMod 8) * h8

/-- The Brown invariant mod 4 is the enhancement value on `r e`. -/
theorem brown_val_four (h : IsPumpAlong Q r e f) (he : e + e = 0) :
    (Q.brown.val : ZMod 4) = Q.q (r e) :=
  val_four_of_two_mul _ _ (h.two_mul_brown he)

/-- The parity of the Brown invariant is the self-pairing of `r e`. -/
theorem brown_val_two_eq_selfPairing (h : IsPumpAlong Q r e f) (he : e + e = 0) :
    (Q.brown.val : ZMod 2) = Q.B (r e) (r e) := by
  rw [← q_val_two, ← h.brown_val_four he, val_two_val_four]

end IsPumpAlong

/-! ## §3. Diagonal Clifford+T matrices -/

/-- `ω^k` for `k : ZMod 8`, with `ω = ζ₈` the Clifford+T phase of `CliffordTGate.ωS`. -/
def omegaPow (k : ZMod 8) : ZOmegaSqrt2 := CliffordTGate.ωS ^ k.val

/-- The one-qubit diagonal matrix `diag(ω^x, ω^y)`. -/
def diag1 (x y : ZMod 8) : Mat2' := !![omegaPow x, 0; 0, omegaPow y]

/-- `T^k = diag(1, ω^k)`. -/
def tPow (k : ZMod 8) : Mat2' := diag1 0 k

/-- `S^m = T^{2m}`. -/
def sPow (m : ZMod 4) : Mat2' := tPow (2 * (m.val : ZMod 8))

/-- `CS^m = diag(1, 1, 1, i^m)`, the controlled `S^m`. -/
def csPow (m : ZMod 4) : Mat4 := ctrl 1 (sPow m)

/-- The two-qubit diagonal matrix with phases `ω^{f(a,b)}`, in first-qubit blocks. -/
def diag2 (f : ZMod 2 × ZMod 2 → ZMod 8) : Mat4 :=
  ctrl (diag1 (f (0, 0)) (f (0, 1))) (diag1 (f (1, 0)) (f (1, 1)))

theorem omegaPow_add : ∀ a b : ZMod 8, omegaPow (a + b) = omegaPow a * omegaPow b := by
  decide +kernel

theorem omegaPow_zero : omegaPow 0 = 1 := by decide +kernel

theorem diag1_eq_smul_tPow : ∀ a t : ZMod 8, diag1 a (a + t) = omegaPow a • tPow t := by
  decide +kernel

theorem tPow_mul : ∀ s t : ZMod 8, tPow s * tPow t = tPow (s + t) := by decide +kernel

/-- `T^k` is the word of `k` copies of the `T` generator. -/
theorem tPow_eq_interp : ∀ k : ZMod 8,
    tPow k = CliffordTGate.interp (List.replicate k.val .T) := by decide +kernel

/-- `S^m` is the word of `m` copies of the `S` generator. -/
theorem sPow_eq_interp : ∀ m : ZMod 4,
    sPow m = CliffordTGate.interp (List.replicate m.val .S) := by decide +kernel

theorem tPow_one : tPow 1 = CliffordTGate.gateMatrix .T := by decide +kernel

theorem sPow_one : sPow 1 = CliffordTGate.gateMatrix .S := by decide +kernel

/-- `CS^1` is the controlled-`S` gate. -/
theorem csPow_one : csPow 1 = ctrl 1 (CliffordTGate.gateMatrix .S) := by
  rw [csPow, sPow_one]

theorem embedFst_tPow : ∀ t : ZMod 8,
    embedFst (tPow t) = ctrl 1 (omegaPow t • (1 : Mat2')) := by decide +kernel

theorem ctrl_smul (c : ZOmegaSqrt2) (P R : Mat2') : ctrl (c • P) (c • R) = c • ctrl P R := by
  ext o i
  simp only [ctrl_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  all_goals first | rfl | exact (mul_zero c).symm

/-- `diag2 f` is the diagonal matrix of the phases `ω^{f p}`. -/
theorem diag2_eq_diagonal (f : ZMod 2 × ZMod 2 → ZMod 8) :
    diag2 f = Matrix.diagonal (fun p : Fin 2 × Fin 2 => omegaPow (f p)) := by
  ext ⟨o₁, o₂⟩ ⟨i₁, i₂⟩
  fin_cases o₁ <;> fin_cases o₂ <;> fin_cases i₁ <;> fin_cases i₂ <;> rfl

/-- A two-qubit phase function written through its first and second differences at the origin
factors as `ω^x · T₁^{t₁} T₂^{t₂} · ctrl(T^c)`. -/
theorem diag2_factor (f : ZMod 2 × ZMod 2 → ZMod 8) (x t₁ t₂ c : ZMod 8)
    (h00 : f (0, 0) = x) (h10 : f (1, 0) = x + t₁) (h01 : f (0, 1) = x + t₂)
    (h11 : f (1, 1) = x + t₁ + t₂ + c) :
    diag2 f = omegaPow x • (embedFst (tPow t₁) * embedSnd (tPow t₂) * ctrl 1 (tPow c)) := by
  have hR : embedFst (tPow t₁) * embedSnd (tPow t₂) * ctrl 1 (tPow c)
      = ctrl (tPow t₂) (omegaPow t₁ • tPow (t₂ + c)) := by
    have h1 : (1 : Mat2') * tPow t₂ = tPow t₂ := Matrix.one_mul _
    have h2 : tPow t₂ * (1 : Mat2') = tPow t₂ := Matrix.mul_one _
    rw [embedFst_tPow, embedSnd_eq_ctrl, ctrl_mul, ctrl_mul, Matrix.smul_mul, Matrix.smul_mul,
      h1, h2, tPow_mul]
  rw [hR, diag2, h00, h10, h01, h11, diag1_eq_smul_tPow,
    show x + t₁ + t₂ + c = (x + t₁) + (t₂ + c) by ring, diag1_eq_smul_tPow, omegaPow_add,
    ← smul_smul, ctrl_smul]

/-- A matrix that is a power of `ω` times a Pauli matrix (`1`, `X`, `Y` or `Z`). -/
def IsPhasePauli (M : Mat2') : Prop :=
  ∃ j : ZMod 8, ∃ g ∈ [CliffordTGate.id, .X, .Y, .Z], M = omegaPow j • CliffordTGate.gateMatrix g

instance : DecidablePred IsPhasePauli := fun M => by unfold IsPhasePauli; infer_instance

/-- **`T^k` sends `X` to a Pauli exactly for even `k`**: `T^k X T^{−k}` is a phase times a Pauli
matrix iff `k` is even. For a diagonal gate this is the Clifford condition, so the odd powers of
`T` are the non-Clifford ones. -/
theorem tPow_conj_X_isPhasePauli_iff : ∀ k : ZMod 8,
    IsPhasePauli (tPow k * CliffordTGate.gateMatrix .X * tPow (-k)) ↔ (k.val : ZMod 2) = 0 := by
  decide +kernel

/-- Conjugation by a diagonal matrix depends only on the difference of its two phases. -/
theorem diag1_conj : ∀ (x y : ZMod 8) (M : Mat2'),
    diag1 x y * M * diag1 (-x) (-y) = tPow (y - x) * M * tPow (-(y - x)) := by
  intro x y M
  have h1 := diag1_eq_smul_tPow x (y - x)
  have h2 := diag1_eq_smul_tPow (-x) (-(y - x))
  rw [show x + (y - x) = y by ring] at h1
  rw [show -x + -(y - x) = -y by ring] at h2
  rw [h1, h2, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← omegaPow_add,
    add_neg_cancel, omegaPow_zero, one_smul]

private lemma neg_odd_eq : ∀ b : ZMod 8, (b.val : ZMod 2) = 1 →
    ∃ m : ZMod 4, -b = 1 + 2 * (m.val : ZMod 8) := by decide

private lemma neg_even_eq : ∀ b : ZMod 8, (b.val : ZMod 2) = 0 →
    ∃ m : ZMod 4, -b = 2 * (m.val : ZMod 8) := by decide

private lemma val_two_neg : ∀ b : ZMod 8, ((-b).val : ZMod 2) = (b.val : ZMod 2) := by decide

/-! ## §4. One qubit: the pump is `T^{−β}` -/

section OneQubit

variable {Q : Z4Quadratic ι} {r : ZMod 2 →+ (ι → ZMod 2)} {f : ZMod 2 → ZMod 8}

private lemma one_add_one_zmod2 : (1 : ZMod 2) + 1 = 0 := by decide

/-- **The one-qubit pump is `T^{−β(Q)}` up to a phase**: the gate `diag(ω^{f 0}, ω^{f 1})` of any
pump equals `ω^{f 0} · T^{−β(Q)}`. -/
theorem pump_one_qubit (h : IsPumpAlong Q r 1 f) :
    diag1 (f 0) (f 1) = omegaPow (f 0) • tPow (-Q.brown) := by
  rw [← diag1_eq_smul_tPow, h.at_zero, sub_eq_add_neg]

/-- **Self-pairing `1` gives `T` times a power of `S`.** If the class `r 1` has self-pairing `1`
(the dual class has self-linking `1/2`), the pump is `ω^{f 0} · T · S^m` for some `m`. This is the
parity corollary of `pump_one_qubit`, which gives the exact exponent `−β(Q)`. -/
theorem pump_one_qubit_T_of_selfPairing (h : IsPumpAlong Q r 1 f) (hl : Q.B (r 1) (r 1) = 1) :
    ∃ m : ZMod 4, diag1 (f 0) (f 1) = omegaPow (f 0) • (CliffordTGate.gateMatrix .T * sPow m) := by
  have hodd : (Q.brown.val : ZMod 2) = 1 := by
    rw [h.brown_val_two_eq_selfPairing one_add_one_zmod2, hl]
  obtain ⟨m, hm⟩ := neg_odd_eq _ hodd
  exact ⟨m, by rw [pump_one_qubit h, hm, ← tPow_mul, tPow_one, sPow]⟩

/-- **Self-pairing `0` gives a power of `S`**: the pump is `ω^{f 0} · S^m` for some `m` (the
parity corollary of `pump_one_qubit`). -/
theorem pump_one_qubit_S_of_selfPairing (h : IsPumpAlong Q r 1 f) (hl : Q.B (r 1) (r 1) = 0) :
    ∃ m : ZMod 4, diag1 (f 0) (f 1) = omegaPow (f 0) • sPow m := by
  have heven : (Q.brown.val : ZMod 2) = 0 := by
    rw [h.brown_val_two_eq_selfPairing one_add_one_zmod2, hl]
  obtain ⟨m, hm⟩ := neg_even_eq _ heven
  exact ⟨m, by rw [pump_one_qubit h, hm, sPow]⟩

/-- **The self-pairing decides whether the pump sends `X` to a Pauli.** Conjugating `X` by the
pump gate gives a phase times a Pauli matrix iff the self-pairing of `r 1` vanishes (for a
diagonal gate, the Clifford condition). -/
theorem pump_one_qubit_phasePauli_iff (h : IsPumpAlong Q r 1 f) :
    IsPhasePauli (diag1 (f 0) (f 1) * CliffordTGate.gateMatrix .X * diag1 (-f 0) (-f 1))
      ↔ Q.B (r 1) (r 1) = 0 := by
  rw [diag1_conj, tPow_conj_X_isPhasePauli_iff, h.at_zero,
    show f 0 - Q.brown - f 0 = -Q.brown by ring, val_two_neg,
    h.brown_val_two_eq_selfPairing one_add_one_zmod2]

/-- The one-qubit restriction map of a class `v`: `a ↦ a • v`. -/
def classHom (v : ι → ZMod 2) : ZMod 2 →+ (ι → ZMod 2) where
  toFun a := a • v
  map_zero' := zero_smul _ _
  map_add' a b := add_smul a b v

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem classHom_one (v : ι → ZMod 2) : classHom v 1 = v := one_smul _ _

/-- The normalized one-qubit pump phase: `0 ↦ 0`, `1 ↦ −β(Q)`. -/
noncomputable def pumpPhase₁ (Q : Z4Quadratic ι) : ZMod 2 → ZMod 8 :=
  fun a => if a = 0 then 0 else -Q.brown

/-- **Existence.** For the characteristic class the pump relation is integrable: `pumpPhase₁` is a
pump. This is the mod-4 van der Blij congruence in the form `β(Q.shift v) = −β(Q)`. -/
theorem isPumpAlong_pumpPhase₁ (Q : Z4Quadratic ι) {v : ι → ZMod 2} (hv : IsCharacteristic Q v) :
    IsPumpAlong Q (classHom v) 1 (pumpPhase₁ Q) := by
  intro a
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
  · rw [map_zero, chainPhase_zero]
    simp [pumpPhase₁]
  · rw [classHom_one, chainPhase, brown_shift_characteristic Q hv, one_add_one_zmod2]
    simp [pumpPhase₁]

/-- Every surface form carries a one-qubit pump, and by `pump_one_qubit` it is `T^{−β(Q)}`. -/
theorem exists_pump_one_qubit (Q : Z4Quadratic ι) :
    ∃ v, IsCharacteristic Q v ∧ IsPumpAlong Q (classHom v) 1 (pumpPhase₁ Q) := by
  obtain ⟨v, hv⟩ := exists_characteristic Q
  exact ⟨v, hv, isPumpAlong_pumpPhase₁ Q hv⟩

/-- **The Kitaev-chain table is a second-level gate.** The Brown invariants of an enhancement and
its shift by `w` form `diag(ω^β, ω^{β − 2q(w)}) = ω^β · S^{−q(w)}`: a phase times a power of `S`,
whatever the class. On `ℝP²` this is `ω · S†` (arXiv:2311.05674, after eq. 75). -/
theorem chainGate_one (Q : Z4Quadratic ι) (w : ι → ZMod 2) :
    diag1 (chainPhase Q 0) (chainPhase Q w) = omegaPow Q.brown • sPow (-(Q.q w)) := by
  have key : ∀ x : ZMod 4, -(2 * (x.val : ZMod 8)) = 2 * (((-x).val : ℕ) : ZMod 8) := by decide
  rw [chainPhase_zero, chainPhase_eq, sub_eq_add_neg, diag1_eq_smul_tPow, key, sPow]

end OneQubit

/-! ## §5. Two qubits: the pump is `T₁^{−β₁} T₂^{−β₂} CS^{q₂(r₂ e₁)}` -/

section TwoQubit

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
variable {Q₁ : Z4Quadratic ι₁} {Q₂ : Z4Quadratic ι₂}
variable {r₁ : ZMod 2 × ZMod 2 →+ (ι₁ → ZMod 2)} {r₂ : ZMod 2 × ZMod 2 →+ (ι₂ → ZMod 2)}
variable {f : ZMod 2 × ZMod 2 → ZMod 8}

private lemma e₁_add_e₂ : ((1, 0) : ZMod 2 × ZMod 2) + (0, 1) = (1, 1) := by decide
private lemma e₂_add_e₁ : ((0, 1) : ZMod 2 × ZMod 2) + (1, 0) = (1, 1) := by decide
private lemma e₁_add_e₁ : ((1, 0) : ZMod 2 × ZMod 2) + (1, 0) = 0 := by decide
private lemma e₂_add_e₂ : ((0, 1) : ZMod 2 × ZMod 2) + (0, 1) = 0 := by decide

private lemma val_inj_of_two_mul : ∀ x y : ZMod 4,
    2 * (x.val : ZMod 8) = 2 * (y.val : ZMod 8) → x = y := by decide

/-- **The `CS` exponent is symmetric.** A function that is a pump in both directions forces
`q₂(r₂ e₁) = q₁(r₁ e₂)` in `ZMod 4` — the symmetry `∫σ₂σ₁σ₁ = ∫σ₁σ₂σ₂` of the linking form,
refined mod 4. -/
theorem pump_two_qubit_symm (h₁ : IsPumpAlong Q₁ r₁ (1, 0) f) (h₂ : IsPumpAlong Q₂ r₂ (0, 1) f) :
    Q₂.q (r₂ (1, 0)) = Q₁.q (r₁ (0, 1)) := by
  have a := h₂.step (1, 0)
  have b := h₁.step (0, 1)
  rw [e₁_add_e₂, h₁.at_zero] at a
  rw [e₂_add_e₁, h₂.at_zero] at b
  exact val_inj_of_two_mul _ _ (by linear_combination b - a)

/-- **The two-qubit pump is `T₁^{−β₁} T₂^{−β₂} CS^{q₂(r₂ e₁)}` up to a phase.** -/
theorem pump_two_qubit (h₁ : IsPumpAlong Q₁ r₁ (1, 0) f) (h₂ : IsPumpAlong Q₂ r₂ (0, 1) f) :
    diag2 f = omegaPow (f 0) •
      (embedFst (tPow (-Q₁.brown)) * embedSnd (tPow (-Q₂.brown)) * csPow (Q₂.q (r₂ (1, 0)))) := by
  have a := h₂.step (1, 0)
  rw [e₁_add_e₂, h₁.at_zero] at a
  exact diag2_factor f (f 0) (-Q₁.brown) (-Q₂.brown) _ rfl
    (by rw [h₁.at_zero]; ring) (by rw [h₂.at_zero]; ring) (by rw [a]; ring)

private lemma odd_of_embed2_one : ∀ s : ZMod 4, embed2 1 = 2 * s → s = 1 ∨ s = 3 := by decide

/-- **Hyperbolic data give `CS` modulo diagonal Cliffords.** If both dual classes have self-pairing
`0` on their own surfaces and the cross class has self-pairing `1` (the hyperbolic linking form on
`(ℤ/2)²`), the pump is `ω^{f 0} · (S^m ⊗ S^n) · CS^s` with `s = 1` or `s = 3`: `CS` or `CS†` up to
a phase and powers of `S` on each qubit. This is the parity corollary of `pump_two_qubit`, which
gives the exact exponents `−β₁`, `−β₂` and `q₂(r₂ e₁)`. -/
theorem pump_two_qubit_CS_of_hyperbolic
    (h₁ : IsPumpAlong Q₁ r₁ (1, 0) f) (h₂ : IsPumpAlong Q₂ r₂ (0, 1) f)
    (h11 : Q₁.B (r₁ (1, 0)) (r₁ (1, 0)) = 0) (h22 : Q₂.B (r₂ (0, 1)) (r₂ (0, 1)) = 0)
    (h12 : Q₂.B (r₂ (1, 0)) (r₂ (1, 0)) = 1) :
    ∃ m n s : ZMod 4, (s = 1 ∨ s = 3) ∧
      diag2 f = omegaPow (f 0) • (embedFst (sPow m) * embedSnd (sPow n) * csPow s) := by
  obtain ⟨m, hm⟩ := neg_even_eq _ (by rw [h₁.brown_val_two_eq_selfPairing e₁_add_e₁, h11])
  obtain ⟨n, hn⟩ := neg_even_eq _ (by rw [h₂.brown_val_two_eq_selfPairing e₂_add_e₂, h22])
  refine ⟨m, n, Q₂.q (r₂ (1, 0)), odd_of_embed2_one _ ?_, ?_⟩
  · have h := Q₂.embed2_B_self (r₂ (1, 0))
    rw [h12] at h
    exact h
  · rw [pump_two_qubit h₁ h₂, hm, hn, sPow, sPow]

end TwoQubit

/-! ## §6. Instances -/

/-- The generator class of the `ℝP²` form is characteristic. -/
theorem rp2_characteristic : IsCharacteristic (stdQuadratic 1) (fun _ => 1) := by
  intro x
  show ∑ i, (1 : ZMod 2) * x i = ∑ i, x i * x i
  refine Finset.sum_congr rfl (fun i _ => ?_)
  generalize x i = a
  revert a; decide

/-- **`ℤ/2` with self-linking `1/2` gives `T†`.** Every pump for the `ℝP²` form (`β = 1`,
self-pairing `1`) along its generator class is `ω^{f 0} · T^{7} = ω^{f 0} · T†`. -/
theorem rp2_pump {f : ZMod 2 → ZMod 8}
    (h : IsPumpAlong (stdQuadratic 1) (classHom fun _ => 1) 1 f) :
    diag1 (f 0) (f 1) = omegaPow (f 0) • tPow 7 := by
  rw [pump_one_qubit h, brown_stdQuadratic]
  rfl

/-- The other enhancement of `ℝP²` (`β = 7`) gives `T` itself. -/
theorem rp2_shift_pump {f : ZMod 2 → ZMod 8}
    (h : IsPumpAlong ((stdQuadratic 1).shift 1) (classHom fun _ => 1) 1 f) :
    diag1 (f 0) (f 1) = omegaPow (f 0) • CliffordTGate.gateMatrix .T := by
  rw [pump_one_qubit h, brown_shift_rp2, ← tPow_one]
  rfl

/-- `T^7` is the inverse of `T`. -/
theorem T_mul_tPow_seven : CliffordTGate.gateMatrix .T * tPow 7 = 1 := by decide +kernel

/-- The `ℝP²` pump exists. -/
theorem rp2_pump_exists :
    IsPumpAlong (stdQuadratic 1) (classHom fun _ => 1) 1 (pumpPhase₁ (stdQuadratic 1)) :=
  isPumpAlong_pumpPhase₁ _ rp2_characteristic

/-- The pump of the other `ℝP²` enhancement exists (the polar form, hence the characteristic
class, is unchanged by a shift). -/
theorem rp2_shift_pump_exists :
    IsPumpAlong ((stdQuadratic 1).shift 1) (classHom fun _ => 1) 1
      (pumpPhase₁ ((stdQuadratic 1).shift 1)) :=
  isPumpAlong_pumpPhase₁ _ rp2_characteristic

/-- The Kitaev-chain gate of `ℝP²` is `ω · S†` (arXiv:2311.05674, after eq. 75). -/
theorem rp2_chainGate :
    diag1 (chainPhase (stdQuadratic 1) 0) (chainPhase (stdQuadratic 1) 1)
      = omegaPow 1 • sPow 3 := by
  rw [chainGate_one, brown_stdQuadratic]
  rfl

/-- Abstract restriction data for the first of two rank-two forms with the pairing of a Klein
bottle: the form's own class goes to its characteristic class `(1,1)`, the other class to the
self-pairing-one class `(1,0)`. -/
def kleinR₁ : ZMod 2 × ZMod 2 →+ (Fin 2 → ZMod 2) where
  toFun a := ![a.1 + a.2, a.1]
  map_zero' := by decide
  map_add' := by decide

/-- Abstract restriction data for the second form (the roles of the two classes exchanged). -/
def kleinR₂ : ZMod 2 × ZMod 2 →+ (Fin 2 → ZMod 2) where
  toFun a := ![a.1 + a.2, a.2]
  map_zero' := by decide
  map_add' := by decide

/-- The data are hyperbolic: self-pairing `0` for each class on its own form, `1` for the cross
class. The polar form is shared by every enhancement, so this covers both instances below. -/
theorem klein_hyperbolic :
    (stdQuadratic 2).B (kleinR₁ (1, 0)) (kleinR₁ (1, 0)) = 0 ∧
      (stdQuadratic 2).B (kleinR₂ (0, 1)) (kleinR₂ (0, 1)) = 0 ∧
      (stdQuadratic 2).B (kleinR₂ (1, 0)) (kleinR₂ (1, 0)) = 1 := by decide

/-- The phase function `(0,0) ↦ 0`, otherwise `6`. -/
def kleinPhase : ZMod 2 × ZMod 2 → ZMod 8 := fun a => if a = 0 then 0 else 6

private lemma klein_table₁ : ∀ a : ZMod 2 × ZMod 2,
    kleinPhase a - kleinPhase (a + (1, 0))
      = ((2 : ℕ) : ZMod 8) - 2 * ((stdForm 2 (kleinR₁ a)).val : ZMod 8) := by decide

private lemma klein_table₂ : ∀ a : ZMod 2 × ZMod 2,
    kleinPhase a - kleinPhase (a + (0, 1))
      = ((2 : ℕ) : ZMod 8) - 2 * ((stdForm 2 (kleinR₂ a)).val : ZMod 8) := by decide

/-- **The hyperbolic data have a pump at the enhancement `stdQuadratic 2`** (`β = 2`):
`kleinPhase` is a pump in both directions. -/
theorem klein_pump :
    IsPumpAlong (stdQuadratic 2) kleinR₁ (1, 0) kleinPhase ∧
      IsPumpAlong (stdQuadratic 2) kleinR₂ (0, 1) kleinPhase := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [chainPhase_eq, brown_stdQuadratic]; exact klein_table₁ a
  · rw [chainPhase_eq, brown_stdQuadratic]; exact klein_table₂ a

/-- **Every pump of these data is `(S† ⊗ S†) · CS` up to a phase**, with `T^6 = S†`. -/
theorem klein_pump_gate {f : ZMod 2 × ZMod 2 → ZMod 8}
    (h₁ : IsPumpAlong (stdQuadratic 2) kleinR₁ (1, 0) f)
    (h₂ : IsPumpAlong (stdQuadratic 2) kleinR₂ (0, 1) f) :
    diag2 f = omegaPow (f 0) •
      (embedFst (tPow 6) * embedSnd (tPow 6) * ctrl 1 (CliffordTGate.gateMatrix .S)) := by
  have hq : (stdQuadratic 2).q (kleinR₂ (1, 0)) = 1 := by decide
  rw [pump_two_qubit h₁ h₂, brown_stdQuadratic, hq, csPow_one]
  rfl

/-- The general hyperbolic theorem applied to these data: the parity statement of
`klein_pump_gate`. -/
theorem klein_pump_CS {f : ZMod 2 × ZMod 2 → ZMod 8}
    (h₁ : IsPumpAlong (stdQuadratic 2) kleinR₁ (1, 0) f)
    (h₂ : IsPumpAlong (stdQuadratic 2) kleinR₂ (0, 1) f) :
    ∃ m n s : ZMod 4, (s = 1 ∨ s = 3) ∧
      diag2 f = omegaPow (f 0) • (embedFst (sPow m) * embedSnd (sPow n) * csPow s) :=
  pump_two_qubit_CS_of_hyperbolic h₁ h₂ klein_hyperbolic.1 klein_hyperbolic.2.1
    klein_hyperbolic.2.2

/-- One of the two enhancements of the same polar form with `β = 0`: `stdQuadratic 2` shifted by
`(0,1)`. The other is the shift by `(1,0)`. -/
def kleinBase : Z4Quadratic (Fin 2) := (stdQuadratic 2).shift ![0, 1]

theorem kleinBase_brown : kleinBase.brown = 0 := by
  have h := chainPhase_eq (stdQuadratic 2) ![0, 1]
  have hq : (stdQuadratic 2).q ![0, 1] = 1 := by decide
  rw [brown_stdQuadratic, hq] at h
  rw [kleinBase, ← chainPhase, h]
  decide

/-- The phase function `(1,1) ↦ 2`, otherwise `0`: the table of `CS`. -/
def csPhase : ZMod 2 × ZMod 2 → ZMod 8 := fun a => if a = (1, 1) then 2 else 0

private lemma kleinBase_table₁ : ∀ a : ZMod 2 × ZMod 2,
    csPhase a - csPhase (a + (1, 0)) = 0 - 2 * ((kleinBase.q (kleinR₁ a)).val : ZMod 8) := by
  decide

private lemma kleinBase_table₂ : ∀ a : ZMod 2 × ZMod 2,
    csPhase a - csPhase (a + (0, 1)) = 0 - 2 * ((kleinBase.q (kleinR₂ a)).val : ZMod 8) := by
  decide

/-- **The hyperbolic data have a pump at `kleinBase`**: `csPhase`. -/
theorem kleinBase_pump :
    IsPumpAlong kleinBase kleinR₁ (1, 0) csPhase ∧
      IsPumpAlong kleinBase kleinR₂ (0, 1) csPhase := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [chainPhase_eq, kleinBase_brown]; exact kleinBase_table₁ a
  · rw [chainPhase_eq, kleinBase_brown]; exact kleinBase_table₂ a

private lemma embed_tPow_zero : embedFst (tPow 0) * embedSnd (tPow 0) = 1 := by decide +kernel

/-- **The hyperbolic form on `(ℤ/2)²` gives `CS`**: at the enhancement `kleinBase`, every pump is
the controlled-`S` gate up to a phase. -/
theorem kleinBase_pump_gate {f : ZMod 2 × ZMod 2 → ZMod 8}
    (h₁ : IsPumpAlong kleinBase kleinR₁ (1, 0) f) (h₂ : IsPumpAlong kleinBase kleinR₂ (0, 1) f) :
    diag2 f = omegaPow (f 0) • ctrl 1 (CliffordTGate.gateMatrix .S) := by
  have hq : kleinBase.q (kleinR₂ (1, 0)) = 1 := by decide
  rw [pump_two_qubit h₁ h₂, kleinBase_brown, neg_zero, hq, csPow_one, embed_tPow_zero]
  congr 1
  exact Matrix.one_mul _

/-- `T^6` is the inverse of `S`. -/
theorem S_mul_tPow_six : CliffordTGate.gateMatrix .S * tPow 6 = 1 := by decide +kernel

end SKEFTHawking.BrownPumpGate
