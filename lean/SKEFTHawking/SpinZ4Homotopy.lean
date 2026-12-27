import SKEFTHawking.A1PeriodicResolution

/-!
# A free resolution of the module behind `Ω₅^{Spin-ℤ₄}`, exact in every degree

`Mtw` is the quotient, in degrees `0` to `6`, of the `A(1)`-module `F₂[a]·U` with
`Sq¹(aⁱU) = i·aⁱ⁺¹U` and `Sq²(aⁱU) = (C(i,2) + 1)·aⁱ⁺²U`. That module is the cohomology of
`Σ⁻²RP^∞₂`, and its `Ext` over `A(1)` is the input of the Adams spectral sequence used for
Spin-`ℤ₄` bordism in low degrees (Campbell, arXiv:1708.04264, §7.8). The condition `w₂ = a²` behind
it is in Tachikawa and Yonekura, arXiv:1805.02772, §3.4. `Mtw` is written here as a left module over
`A1op`, whose product in the basis `E` is the Milnor product.

This module gives a free resolution of `Mtw` in closed form in every homological degree, with a
closed-form `F₂`-linear contracting homotopy, in the manner of `A1PeriodicResolution`.

## Generators

For `k, n ≥ 0`, with homological degree `s` and internal degree `t`:

| generator | `s` | `t` |
|---|---|---|
| `(k, a n)` | `4k + n` | `12k + n` |
| `(k, c n)` | `4k + n + 2` | `12k + n + 6` |
| `(k, p0)`, `(k, p1)` | `4k`, `4k + 1` | `12k + 1`, `12k + 2` |
| `(k, q0)` to `(k, q3)` | `4k` to `4k + 3` | `12k + 5` to `12k + 8` |
| `(k, r1)`, `(k, r2)`, `(k, r3)` | `4k + 1`, `4k + 2`, `4k + 3` | `12k + 7`, `12k + 9`, `12k + 12` |

## Results

* `R_sq1`, `R_sq2`: `Sq¹` and `Sq²` act on `Mtw` by the two formulas above.
* `homotopy_E`: `d (h p) + h (d p) + σ (ε p) = p` on every basis element `p = E i · g`.

`SpinZ4Resolution` deduces exactness in every degree, and `SpinZ4Ext` the derived `Ext` groups.

## Scope

The passage from `F₂[a]·U` to its quotient `Mtw` is not formalized. The kernel starts in degree
`7`, so on paper it does not affect stems up to `5`. It does change stem `6` (see `SpinZ4Ext`). No topology is formalized: no bordism group,
no spectrum and no spectral sequence. The differential and the homotopy were found by an exact
computation outside Lean; nothing depends on it, since every identity is proved below.
-/

namespace SKEFTHawking.A1.SpinZ4

open SKEFTHawking.A1 Finsupp
open SKEFTHawking.A1.Periodic (E coordA coordA_E span_E_top)

set_option linter.unusedSimpArgs false

/-! ## The module -/

/-- The underlying `F₂`-space of the module, with basis `aⁱU` for `i = 0, …, 6`. A type of its own,
so that the pointwise action of `A1op` through the trivial module is not found on it. -/
def Mtw : Type := Fin 7 → F2

instance : AddCommGroup Mtw := inferInstanceAs (AddCommGroup (Fin 7 → F2))
instance : Module F2 Mtw := inferInstanceAs (Module F2 (Fin 7 → F2))
instance : DecidableEq Mtw := inferInstanceAs (DecidableEq (Fin 7 → F2))

/-- The action of the eight Milnor basis elements: column `i` of `R j` is `E j · aⁱU`. -/
def R : Idx → Matrix (Fin 7) (Fin 7) F2 :=
  ![!![1,0,0,0,0,0,0; 0,1,0,0,0,0,0; 0,0,1,0,0,0,0; 0,0,0,1,0,0,0; 0,0,0,0,1,0,0; 0,0,0,0,0,1,0; 0,0,0,0,0,0,1],
    !![0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,1,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,1,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,0,1,0],
    !![0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 1,0,0,0,0,0,0; 0,1,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,1,0,0],
    !![0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,1,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,0,0,0],
    !![0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,1,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,1,0,0,0],
    !![0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,0,0,0],
    !![0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,1,0,0,0,0,0],
    !![0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,0,0,0; 0,0,0,0,0,0,0]]


/-- **`Sq¹(aⁱU) = i·aⁱ⁺¹U`.** -/
theorem R_sq1 : ∀ r i : Fin 7, R 1 r i = if r.val = i.val + 1 then (i.val : F2) else 0 := by
  intro r i; fin_cases r <;> fin_cases i <;> decide

/-- **`Sq²(aⁱU) = (C(i,2) + 1)·aⁱ⁺²U`.** -/
theorem R_sq2 : ∀ r i : Fin 7,
    R 2 r i = if r.val = i.val + 2 then ((i.val.choose 2 + 1 : ℕ) : F2) else 0 := by
  intro r i; fin_cases r <;> fin_cases i <;> decide

/-- The action as an `F₂`-linear map to matrices. -/
noncomputable def rhoLin : A1op →ₗ[F2] Matrix (Fin 7) (Fin 7) F2 :=
  ∑ i, ((LinearMap.proj i).comp coordA).smulRight (R i)

theorem rhoLin_E (i : Idx) : rhoLin (E i) = R i := by
  simp [rhoLin, coordA_E, Pi.single_apply]

theorem rhoLin_mul_E (i j : Idx) : rhoLin (E i * E j) = R i * R j := by
  fin_cases i <;> fin_cases j <;> simp [rhoLin_E] <;> decide

theorem rhoLin_mul (x y : A1op) : rhoLin (x * y) = rhoLin x * rhoLin y := by
  have hx : x ∈ Submodule.span F2 (Set.range E) := by rw [span_E_top]; trivial
  have hy : y ∈ Submodule.span F2 (Set.range E) := by rw [span_E_top]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; rw [rhoLin_mul_E, rhoLin_E, rhoLin_E]
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add, map_add, map_add, hy, hz, mul_add]
    | smul c y _ hy => rw [mul_smul_comm, map_smul, map_smul, hy, mul_smul_comm]
  | zero => simp
  | add x z _ _ hx hz => rw [add_mul, map_add, map_add, hx, hz, add_mul]
  | smul c x _ hx => rw [smul_mul_assoc, map_smul, map_smul, hx, smul_mul_assoc]

theorem E_zero_eq_one : E 0 = 1 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  exact Lmat_zero_eq_one

theorem rhoLin_one : rhoLin 1 = 1 := by
  rw [← E_zero_eq_one, rhoLin_E]; decide

/-- `Mtw` as a left module over `A1op`. -/
noncomputable instance : Module A1op Mtw where
  smul x m := (rhoLin x).mulVec m
  one_smul m := by change (rhoLin 1).mulVec m = m; rw [rhoLin_one]; exact Matrix.one_mulVec (m : Fin 7 → F2)
  mul_smul x y m := by
    change (rhoLin (x * y)).mulVec m = (rhoLin x).mulVec ((rhoLin y).mulVec m)
    rw [rhoLin_mul]; exact (Matrix.mulVec_mulVec (m : Fin 7 → F2) _ _).symm
  smul_zero x := Matrix.mulVec_zero _
  smul_add x m n := Matrix.mulVec_add _ _ _
  add_smul x y m := by
    change (rhoLin (x + y)).mulVec m = (rhoLin x).mulVec m + (rhoLin y).mulVec m
    rw [map_add]; exact Matrix.add_mulVec _ _ (m : Fin 7 → F2)
  zero_smul m := by change (rhoLin 0).mulVec m = 0; rw [map_zero]; exact Matrix.zero_mulVec (m : Fin 7 → F2)

theorem smul_def (x : A1op) (m : Mtw) : x • m = (rhoLin x).mulVec m := rfl

/-- The basis element `aⁱU`. -/
def u (i : Fin 7) : Mtw := (Pi.single i 1 : Fin 7 → F2)

/-- `E i • m` computed by the table `R`. -/
theorem E_smul (i : Idx) (m : Mtw) : E i • m = (R i).mulVec m := by
  rw [smul_def, rhoLin_E]

/-! ## The resolution -/

/-- The families of free generators. -/
inductive Typ
  | a (n : ℕ)
  | c (n : ℕ)
  | p0 | p1
  | q0 | q1 | q2 | q3
  | r1 | r2 | r3
  deriving DecidableEq

open Typ

/-- A generator: a family member and the number `k` of periods. -/
abbrev Gen := ℕ × Typ

/-- The total free module on all generators. -/
abbrev Pt := Gen →₀ A1op

/-- The term of the differential of `a n` that lowers `k`. -/
noncomputable def corr : ℕ → ℕ → Pt
  | 0, _ => 0
  | k + 1, n => single (k, c (n + 1)) (E 6)

/-- The differential on generators. -/
noncomputable def dGen : Gen → Pt
  | (0, a 0) => 0
  | (k + 1, a 0) => single (k, q3) (E 5) + corr (k + 1) 0
  | (k, a (n + 1)) => single (k, a n) (E 1) + corr k (n + 1)
  | (k, c 0) => single (k, p1) (E 5) + single (k, a 1) (E 6)
  | (k, c (n + 1)) => single (k, c n) (E 1) + single (k, a (n + 2)) (E 6)
  | (0, p0) => 0
  | (k + 1, p0) => single (k, r3) (E 1) + single (k, q3) (E 6)
  | (k, p1) => single (k, p0) (E 1) + single (k, a 0) (E 2)
  | (0, q0) => 0
  | (k + 1, q0) => single (k, r3) (E 6)
  | (k, q1) => single (k, q0) (E 1) + single (k, p0) (E 6)
  | (k, q2) => single (k, q1) (E 1) + single (k, p1) (E 6)
  | (k, q3) => single (k, q2) (E 1) + single (k, c 0) (E 2)
  | (k, r1) => single (k, q0) (E 2)
  | (k, r2) => single (k, r1) (E 2) + single (k, q1) (E 3)
  | (k, r3) => single (k, r2) (E 3) + single (k, q2) (E 6)

/-- The differential, `A(1)ᵒᵖ`-linear by construction. -/
noncomputable def d : Pt →ₗ[A1op] Pt := Finsupp.linearCombination A1op dGen

theorem d_single (g : Gen) (x : A1op) : d (single g x) = x • dGen g := by simp [d]

/-- The augmentation on generators: `a 0 ↦ U`, `p0 ↦ aU`, `q0 ↦ a⁵U`. -/
def epsGen : Gen → Mtw
  | (0, a 0) => u 0
  | (0, p0) => u 1
  | (0, q0) => u 5
  | _ => 0

/-- The augmentation on the total module. -/
noncomputable def epsT : Pt →ₗ[A1op] Mtw := Finsupp.linearCombination A1op epsGen

theorem epsT_single (g : Gen) (x : A1op) : epsT (single g x) = x • epsGen g := by simp [epsT]

/-- The contracting homotopy on the `F₂`-basis: `H g i` is the image of `E i · g`. -/
noncomputable def H : Gen → Idx → Pt
  | (k, a 0) =>
      ![0, single (k, a 1) (E 0), single (k, p1) (E 0), single (k, p1) (E 1),
        single (k, a 1) (E 2) + single (k, p1) (E 1), single (k, a 1) (E 3),
        single (k, p1) (E 3) + single (k, p1) (E 4), single (k, a 1) (E 6)]
  | (k, a (n + 1)) =>
      ![0, single (k, a (n + 2)) (E 0), 0, 0, single (k, a (n + 2)) (E 2),
        single (k, a (n + 2)) (E 3), 0, single (k, a (n + 2)) (E 6)]
  | (k, c 0) =>
      ![0, single (k, c 1) (E 0), single (k, q3) (E 0), single (k, q3) (E 1),
        single (k, c 1) (E 2) + single (k, q3) (E 1), single (k, c 1) (E 3),
        single (k, q3) (E 3) + single (k, q3) (E 4), single (k, c 1) (E 6)]
  | (k, c (n + 1)) =>
      ![0, single (k, c (n + 2)) (E 0), 0, 0, single (k, c (n + 2)) (E 2),
        single (k, c (n + 2)) (E 3), 0, single (k, c (n + 2)) (E 6)]
  | (k, p0) =>
      ![0, 0, 0, single (k, a 1) (E 4) + single (k, p1) (E 2), 0, single (k, p1) (E 3),
        single (k, q1) (E 0), single (k, q1) (E 1)]
  | (k, p1) =>
      ![0, 0, single (k, a 2) (E 2), 0, 0, single (k, c 0) (E 0), single (k, q2) (E 0),
        single (k, q2) (E 1)]
  | (k, q0) =>
      ![0, 0, single (k, r1) (E 0), single (k, r1) (E 1),
        single (k, q1) (E 2) + single (k, r1) (E 1), single (k, r1) (E 2), single (k, r1) (E 4),
        single (k, r1) (E 5)]
  | (k, q1) =>
      ![0, 0, 0, single (k, r2) (E 0), single (k, q2) (E 2) + single (k, r2) (E 0),
        single (k, q2) (E 4), single (k, r2) (E 2), single (k, r2) (E 3)]
  | (k, q2) =>
      ![0, 0, 0, single (k, c 1) (E 4) + single (k, q3) (E 2), 0, single (k, q3) (E 3),
        single (k, r3) (E 0), single (k, r3) (E 1)]
  | (k, q3) =>
      ![0, 0, single (k, c 2) (E 2), 0, 0, single (k + 1, a 0) (E 0), single (k + 1, p0) (E 0),
        single (k + 1, p0) (E 1)]
  | (k, r1) =>
      ![0, 0, 0, single (k, r2) (E 1), 0, 0, single (k, r2) (E 3) + single (k, r2) (E 4),
        single (k, r2) (E 5)]
  | (k, r2) =>
      ![0, 0, 0, 0, 0, 0, single (k, r3) (E 2), single (k, r3) (E 4)]
  | (k, r3) =>
      ![0, 0, 0, single (k + 1, p0) (E 2), 0, single (k + 1, p0) (E 4), single (k + 1, q0) (E 0),
        single (k + 1, q0) (E 1)]

noncomputable def hGen (g : Gen) : A1op →ₗ[F2] Pt :=
  ∑ i, ((LinearMap.proj i).comp coordA).smulRight (H g i)

theorem hGen_E (g : Gen) (i : Idx) : hGen g (E i) = H g i := by
  simp [hGen, coordA_E, Pi.single_apply]

/-- The contracting homotopy, `F₂`-linear. -/
noncomputable def h : Pt →ₗ[F2] Pt := Finsupp.lsum F2 hGen

theorem h_single_E (g : Gen) (i : Idx) : h (single g (E i)) = H g i := by simp [h, hGen_E]

/-- The section of the augmentation on the basis of `Mtw`. -/
noncomputable def secGen : Fin 7 → Pt :=
  ![single (0, a 0) (E 0), single (0, p0) (E 0), single (0, p0) (E 1), single (0, p0) (E 2),
    single (0, p0) (E 4), single (0, q0) (E 0), single (0, q0) (E 1)]

/-- The section of the augmentation, `F₂`-linear. -/
noncomputable def sec : Mtw →ₗ[F2] Pt :=
  ∑ i, ((LinearMap.proj i : (Fin 7 → F2) →ₗ[F2] F2)).smulRight (secGen i)

theorem sec_apply (m : Mtw) : sec m = ∑ i : Fin 7, m i • secGen i := by
  exact (LinearMap.sum_apply _ _ (m : Fin 7 → F2)).trans rfl

theorem sec_u (i : Fin 7) : sec (u i) = secGen i := by
  refine (sec_apply _).trans ?_
  change ∑ j, (Pi.single i 1 : Fin 7 → F2) j • secGen j = _
  simp [Pi.single_apply]

theorem R_mulVec_u0 : ∀ (i : Idx) (r : Fin 7), (R i).mulVec (Pi.single 0 1 : Fin 7 → F2) r =
    (![Pi.single 0 1, 0, Pi.single 2 1, 0, 0, 0, 0, 0] :
      Fin 8 → Fin 7 → F2) i r := by decide

theorem E_smul_u0 (i : Idx) :
    E i • u 0 = (![u 0, 0, u 2, 0, 0, 0, 0, 0] : Fin 8 → Mtw) i := by
  rw [E_smul]; refine (funext (R_mulVec_u0 i)).trans ?_; fin_cases i <;> rfl

theorem sec_E_smul_u0 (i : Idx) :
    sec (E i • u 0) = (![secGen 0, 0, secGen 2, 0, 0, 0, 0, 0] : Fin 8 → Pt) i := by
  rw [E_smul_u0]; fin_cases i <;> simp [sec_u]

theorem R_mulVec_u1 : ∀ (i : Idx) (r : Fin 7), (R i).mulVec (Pi.single 1 1 : Fin 7 → F2) r =
    (![Pi.single 1 1, Pi.single 2 1, Pi.single 3 1, Pi.single 4 1, Pi.single 4 1, 0, Pi.single 6 1, 0] :
      Fin 8 → Fin 7 → F2) i r := by decide

theorem E_smul_u1 (i : Idx) :
    E i • u 1 = (![u 1, u 2, u 3, u 4, u 4, 0, u 6, 0] : Fin 8 → Mtw) i := by
  rw [E_smul]; refine (funext (R_mulVec_u1 i)).trans ?_; fin_cases i <;> rfl

theorem sec_E_smul_u1 (i : Idx) :
    sec (E i • u 1) = (![secGen 1, secGen 2, secGen 3, secGen 4, secGen 4, 0, secGen 6, 0] : Fin 8 → Pt) i := by
  rw [E_smul_u1]; fin_cases i <;> simp [sec_u]

theorem R_mulVec_u5 : ∀ (i : Idx) (r : Fin 7), (R i).mulVec (Pi.single 5 1 : Fin 7 → F2) r =
    (![Pi.single 5 1, Pi.single 6 1, 0, 0, 0, 0, 0, 0] :
      Fin 8 → Fin 7 → F2) i r := by decide

theorem E_smul_u5 (i : Idx) :
    E i • u 5 = (![u 5, u 6, 0, 0, 0, 0, 0, 0] : Fin 8 → Mtw) i := by
  rw [E_smul]; refine (funext (R_mulVec_u5 i)).trans ?_; fin_cases i <;> rfl

theorem sec_E_smul_u5 (i : Idx) :
    sec (E i • u 5) = (![secGen 5, secGen 6, 0, 0, 0, 0, 0, 0] : Fin 8 → Pt) i := by
  rw [E_smul_u5]; fin_cases i <;> simp [sec_u]

theorem add_self_Pt (x : Pt) : x + x = 0 := by
  ext g
  exact CharTwo.add_self_eq_zero (R := A1op) (x g)

theorem add_self_left_Pt (x y : Pt) : x + (x + y) = y := by
  rw [← add_assoc, add_self_Pt, zero_add]

theorem add_assoc_Pt (x y z : Pt) : x + y + z = x + (y + z) := add_assoc x y z

theorem add_comm_Pt (x y : Pt) : x + y = y + x := add_comm x y

theorem add_left_comm_Pt (x y z : Pt) : x + (y + z) = y + (x + z) := add_left_comm x y z

/-! ## The homotopy identity -/

/-- Evaluate one basis case of an identity between `d`, `h`, `sec` and sums of generators. -/
macro "z4_case" : tactic => `(tactic|
  ((simp [h_single_E, d_single, H, dGen, corr, epsT_single, epsGen, sec_E_smul_u0, sec_E_smul_u1,
      sec_E_smul_u5, secGen, smul_add, Finsupp.smul_single, single_add, Nat.add_assoc]) <;>
   (simp only [add_assoc_Pt, add_left_comm_Pt, add_comm_Pt, add_self_Pt, add_self_left_Pt,
      add_zero, zero_add])))

/-- The homotopy identity at the basis element `E i · g`. -/
def HomotopyAt (g : Gen) (i : Idx) : Prop :=
  d (h (single g (E i))) + h (d (single g (E i))) + sec (epsT (single g (E i))) = single g (E i)

theorem homotopy_a_zero_0 (i : Idx) : HomotopyAt (0, a 0) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_a_zero_1 (i : Idx) : HomotopyAt (0, a 1) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_a_zero_ge2 (n : ℕ) (i : Idx) : HomotopyAt (0, a (n + 2)) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_a_succ_0 (k : ℕ) (i : Idx) : HomotopyAt (k + 1, a 0) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_a_succ_1 (k : ℕ) (i : Idx) : HomotopyAt (k + 1, a 1) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_a_succ_ge2 (k : ℕ) (n : ℕ) (i : Idx) : HomotopyAt (k + 1, a (n + 2)) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_c_zero_0 (i : Idx) : HomotopyAt (0, c 0) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_c_zero_1 (i : Idx) : HomotopyAt (0, c 1) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_c_zero_ge2 (n : ℕ) (i : Idx) : HomotopyAt (0, c (n + 2)) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_c_succ_0 (k : ℕ) (i : Idx) : HomotopyAt (k + 1, c 0) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_c_succ_1 (k : ℕ) (i : Idx) : HomotopyAt (k + 1, c 1) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_c_succ_ge2 (k : ℕ) (n : ℕ) (i : Idx) : HomotopyAt (k + 1, c (n + 2)) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_p0 (k : ℕ) (i : Idx) : HomotopyAt (k, p0) i := by
  unfold HomotopyAt; rcases k with _ | k <;> fin_cases i <;> z4_case

theorem homotopy_p1 (k : ℕ) (i : Idx) : HomotopyAt (k, p1) i := by
  unfold HomotopyAt; rcases k with _ | k <;> fin_cases i <;> z4_case

theorem homotopy_q0 (k : ℕ) (i : Idx) : HomotopyAt (k, q0) i := by
  unfold HomotopyAt; rcases k with _ | k <;> fin_cases i <;> z4_case

theorem homotopy_q1 (k : ℕ) (i : Idx) : HomotopyAt (k, q1) i := by
  unfold HomotopyAt; rcases k with _ | k <;> fin_cases i <;> z4_case

theorem homotopy_q2 (k : ℕ) (i : Idx) : HomotopyAt (k, q2) i := by
  unfold HomotopyAt; rcases k with _ | k <;> fin_cases i <;> z4_case

theorem homotopy_q3 (k : ℕ) (i : Idx) : HomotopyAt (k, q3) i := by
  unfold HomotopyAt; rcases k with _ | k <;> fin_cases i <;> z4_case

theorem homotopy_r1 (k : ℕ) (i : Idx) : HomotopyAt (k, r1) i := by
  unfold HomotopyAt; rcases k with _ | k <;> fin_cases i <;> z4_case

theorem homotopy_r2 (k : ℕ) (i : Idx) : HomotopyAt (k, r2) i := by
  unfold HomotopyAt; rcases k with _ | k <;> fin_cases i <;> z4_case

theorem homotopy_r3 (k : ℕ) (i : Idx) : HomotopyAt (k, r3) i := by
  unfold HomotopyAt; rcases k with _ | k <;> fin_cases i <;> z4_case

/-- The homotopy identity on a basis element. -/
theorem homotopy_E (g : Gen) (i : Idx) : HomotopyAt g i := by
  obtain ⟨k, t⟩ := g
  cases t with
  | a n =>
    rcases k with _ | k <;> rcases n with _ | _ | n
    · exact homotopy_a_zero_0 i
    · exact homotopy_a_zero_1 i
    · exact homotopy_a_zero_ge2 n i
    · exact homotopy_a_succ_0 k i
    · exact homotopy_a_succ_1 k i
    · exact homotopy_a_succ_ge2 k n i
  | c n =>
    rcases k with _ | k <;> rcases n with _ | _ | n
    · exact homotopy_c_zero_0 i
    · exact homotopy_c_zero_1 i
    · exact homotopy_c_zero_ge2 n i
    · exact homotopy_c_succ_0 k i
    · exact homotopy_c_succ_1 k i
    · exact homotopy_c_succ_ge2 k n i
  | p0 => exact homotopy_p0 k i
  | p1 => exact homotopy_p1 k i
  | q0 => exact homotopy_q0 k i
  | q1 => exact homotopy_q1 k i
  | q2 => exact homotopy_q2 k i
  | q3 => exact homotopy_q3 k i
  | r1 => exact homotopy_r1 k i
  | r2 => exact homotopy_r2 k i
  | r3 => exact homotopy_r3 k i

end SKEFTHawking.A1.SpinZ4
