import SKEFTHawking.A1PeriodicResolution

/-!
# A free resolution of the module behind `Ω₅^{Spin-ℤ₄}`, exact in every degree

`Mtw` is the `A(1)`-module `F₂[a]·U` with `Sq¹(aⁱU) = i·aⁱ⁺¹U` and
`Sq²(aⁱU) = (C(i,2) + 1)·aⁱ⁺²U`, for all `i ≥ 0`. It is the cohomology of `Σ⁻²RP^∞₂`, and its `Ext`
over `A(1)` is the input of the Adams spectral sequence used for Spin-`ℤ₄` bordism in stems below `8`
(Campbell, arXiv:1708.04264, §7.8). The condition `w₂ = a²` behind it is in Tachikawa and Yonekura,
arXiv:1805.02772, §3.4. `Mtw` is written here as a left module over `A1op`, whose product in the
basis `E` is the Milnor product.

This module gives a free resolution of `Mtw` in closed form in every homological degree, with a
closed-form `F₂`-linear contracting homotopy, in the manner of `A1PeriodicResolution`. The module
and the resolution are not finitely generated.

## Generators

For `l, n ≥ 0`, with homological degree `s`, internal degree `t` and stem `t - s`:

| generator | `s` | `t` | stem |
|---|---|---|---|
| `tw l n` | `2l + n` | `6l + n` | `4l` |
| `ev l n` | `2l` | `4(l + n) + 1 + 2l` | `4(l + n) + 1` |
| `od l n` | `2l + 1` | `4(l + n) + 2 + 2l` | `4(l + n) + 1` |

## Results

* `mtw_sq1`, `mtw_sq2`: `Sq¹` and `Sq²` act on `Mtw` by the two formulas above.
* `homotopy_E`: `d (h p) + h (d p) + σ (ε p) = p` on every basis element `p = E i · g`.

`SpinZ4Resolution` deduces exactness in every degree, and `SpinZ4Ext` the derived `Ext` groups.

## Scope

No topology is formalized: no bordism group, no spectrum and no spectral sequence. The differential
and the homotopy were found by an exact computation outside Lean; nothing depends on it, since every
identity is proved below.
-/

namespace SKEFTHawking.A1.SpinZ4

open SKEFTHawking.A1 Finsupp
open SKEFTHawking.A1.Periodic (E coordA coordA_E span_E_top)

set_option linter.unusedSimpArgs false

/-! ## The module -/

/-- The underlying `F₂`-space of the module, with basis `aⁱU` for `i ≥ 0`. A type of its own, so
that the pointwise action of `A1op` through the trivial module is not found on it. -/
def Mtw : Type := ℕ →₀ F2

noncomputable instance : AddCommGroup Mtw := inferInstanceAs (AddCommGroup (ℕ →₀ F2))
noncomputable instance : Module F2 Mtw := inferInstanceAs (Module F2 (ℕ →₀ F2))

/-- The basis element `aⁱU`. -/
noncomputable def u (i : ℕ) : Mtw := (single i 1 : ℕ →₀ F2)

/-- The degree of a Milnor basis element: `1, Sq¹, Sq², Sq³, Q₁, …` in degrees
`0, 1, 2, 3, 3, 4, 5, 6`. -/
def ideg : Idx → ℕ := ![0, 1, 2, 3, 3, 4, 5, 6]

/-- The coefficient of `E j · aⁱU`, which depends on `i` modulo `4`. -/
def cf : Idx → Fin 4 → F2 :=
  ![![1, 1, 1, 1],
    ![0, 1, 0, 1],
    ![1, 1, 0, 0],
    ![0, 1, 0, 0],
    ![0, 1, 0, 1],
    ![0, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 0, 0]]

/-- The residue of an exponent modulo `4`. -/
def res (m : ℕ) : Fin 4 := ⟨m % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The action of the Milnor basis elements: `E j · aⁱU = cf j (i mod 4) · aⁱ⁺ᵈU`, `d` the degree
of `E j`. -/
noncomputable def R (j : Idx) : Module.End F2 (ℕ →₀ F2) :=
  Finsupp.linearCombination F2 fun m => single (m + ideg j) (cf j (res m))

theorem R_single (j : Idx) (m : ℕ) (c : F2) :
    R j (single m c) = single (m + ideg j) (c * cf j (res m)) := by
  simp [R]

theorem res_add (m n : ℕ) : res (m + n) = res m + res n := by
  apply Fin.ext
  simp [res, Fin.val_add]

/-- The action as an `F₂`-linear map to endomorphisms. -/
noncomputable def rhoLin : A1op →ₗ[F2] Module.End F2 (ℕ →₀ F2) :=
  ∑ i, ((LinearMap.proj i).comp coordA).smulRight (R i)

theorem rhoLin_E (i : Idx) : rhoLin (E i) = R i := by
  simp [rhoLin, coordA_E, Pi.single_apply]

theorem rhoLin_mul_E (i j : Idx) : rhoLin (E i * E j) = R i * R j := by
  refine Finsupp.lhom_ext' fun m => LinearMap.ext_ring ?_
  change rhoLin (E i * E j) (single m 1) = R i (R j (single m 1))
  rw [R_single, R_single, res_add]
  generalize hr : res m = r
  fin_cases i <;> fin_cases j <;>
    simp [-Finsupp.single_mul, rhoLin_E, R_single, hr, ideg, Nat.add_assoc] <;>
    (try rw [← Finsupp.single_add]) <;> fin_cases r <;>
    simp [-Finsupp.single_mul, cf, res]
  rw [← Finsupp.single_add]
  simp [show (1 : F2) + 1 = 0 from rfl]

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

theorem R_zero : R 0 = 1 := by
  apply Finsupp.lhom_ext
  intro m c
  rw [R_single]
  generalize res m = r
  fin_cases r <;> simp [cf, ideg]

theorem rhoLin_one : rhoLin 1 = 1 := by rw [← E_zero_eq_one, rhoLin_E, R_zero]

/-- `Mtw` as a left module over `A1op`. -/
noncomputable instance : Module A1op Mtw where
  smul x m := rhoLin x (m : ℕ →₀ F2)
  one_smul m := by change rhoLin 1 (m : ℕ →₀ F2) = m; rw [rhoLin_one]; rfl
  mul_smul x y m := by
    change rhoLin (x * y) (m : ℕ →₀ F2) = rhoLin x (rhoLin y (m : ℕ →₀ F2))
    rw [rhoLin_mul]; rfl
  smul_zero x := map_zero (rhoLin x)
  smul_add x m n := map_add (rhoLin x) (m : ℕ →₀ F2) n
  add_smul x y m := by
    change rhoLin (x + y) (m : ℕ →₀ F2) = rhoLin x (m : ℕ →₀ F2) + rhoLin y (m : ℕ →₀ F2)
    rw [map_add]; rfl
  zero_smul m := by change rhoLin 0 (m : ℕ →₀ F2) = 0; rw [map_zero]; rfl

/-- `E j · aⁱU` computed by the table `cf`. -/
theorem E_smul_u (j : Idx) (m : ℕ) : E j • u m = cf j (res m) • u (m + ideg j) := by
  have h : E j • u m = R j (single m 1) := by
    change rhoLin (E j) (single m 1 : ℕ →₀ F2) = _
    rw [rhoLin_E]
  rw [h, R_single, one_mul]
  exact (Finsupp.smul_single_one _ _).symm

theorem four_cases (m : ℕ) : ∃ q, ∃ r : Fin 4, m = 4 * q + r.val :=
  ⟨m / 4, res m, by simp only [res]; omega⟩

theorem res_four (q : ℕ) (r : Fin 4) : res (4 * q + r.val) = r := by
  apply Fin.ext; simp only [res]; omega

/-- **`Sq¹(aⁱU) = i·aⁱ⁺¹U`.** -/
theorem mtw_sq1 (m : ℕ) : E 1 • u m = (m : F2) • u (m + 1) := by
  rw [E_smul_u]
  have h : cf 1 (res m) = (m : F2) := by
    obtain ⟨q, r, rfl⟩ := four_cases m
    rw [res_four]
    have h4 : (4 : F2) = 0 := by decide
    push_cast
    rw [h4, zero_mul, zero_add]
    fin_cases r <;> decide
  rw [h]; rfl

theorem choose_two_mod (q r : ℕ) : (((4 * q + r).choose 2 : ℕ) : F2) = ((r.choose 2 : ℕ) : F2) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : 4 * (q + 1) + r = 4 * q + r + 1 + 1 + 1 + 1 := by ring
    rw [e]
    simp only [Nat.choose_succ_succ' _ 1, Nat.choose_one_right]
    push_cast
    rw [ih]
    have h4 : (4 : F2) = 0 := by decide
    have h2 : (2 : F2) = 0 := by decide
    linear_combination ((8 * q + 2 * r + 3 : F2)) * h2

/-- **`Sq²(aⁱU) = (C(i,2) + 1)·aⁱ⁺²U`.** -/
theorem mtw_sq2 (m : ℕ) : E 2 • u m = ((m.choose 2 + 1 : ℕ) : F2) • u (m + 2) := by
  rw [E_smul_u]
  have h : cf 2 (res m) = ((m.choose 2 + 1 : ℕ) : F2) := by
    obtain ⟨q, r, rfl⟩ := four_cases m
    rw [res_four]
    push_cast
    rw [choose_two_mod]
    fin_cases r <;> decide
  rw [h]; rfl

theorem E_smul_u_zero (i : Idx) :
    E i • u 0 = (![u 0, 0, u 2, 0, 0, 0, 0, 0] : Fin 8 → Mtw) i := by
  rw [E_smul_u, show res 0 = 0 from rfl]
  fin_cases i <;> simp [cf, ideg]

theorem E_smul_u_one (n : ℕ) (i : Idx) :
    E i • u (4 * n + 1) = (![u (4 * n + 1), u (4 * n + 2), u (4 * n + 3), u (4 * n + 4),
      u (4 * n + 4), 0, u (4 * n + 6), 0] : Fin 8 → Mtw) i := by
  rw [E_smul_u, show res (4 * n + 1) = 1 from res_four n 1]
  fin_cases i <;> simp [cf, ideg]

/-! ## The resolution -/

/-- The free generators: the infinite towers `tw`, and the finite towers in even (`ev`) and odd
(`od`) height. -/
inductive Gen
  | tw (l n : ℕ)
  | ev (l n : ℕ)
  | od (l n : ℕ)
  deriving DecidableEq

open Gen

/-- The total free module on all generators. -/
abbrev Pt := Gen →₀ A1op

/-- The differential on generators. -/
noncomputable def dGen : Gen → Pt
  | tw 0 0 => 0
  | tw 0 (n + 1) => single (tw 0 n) (E 1)
  | tw (l + 1) 0 => single (od l 0) (E 5) + single (tw l 1) (E 6)
  | tw (l + 1) (n + 1) => single (tw (l + 1) n) (E 1) + single (tw l (n + 2)) (E 6)
  | ev 0 _ => 0
  | ev (l + 1) n => single (od l (n + 1)) (E 1) + single (od l n) (E 6)
  | od l 0 => single (ev l 0) (E 1) + single (tw l 0) (E 2)
  | od l (n + 1) => single (ev l (n + 1)) (E 1) + single (ev l n) (E 6)

/-- The differential, `A(1)`-linear by construction. -/
noncomputable def d : Pt →ₗ[A1op] Pt := Finsupp.linearCombination A1op dGen

theorem d_single (g : Gen) (x : A1op) : d (single g x) = x • dGen g := by simp [d]

/-- The augmentation on generators: `tw 0 0 ↦ U`, `ev 0 n ↦ a⁴ⁿ⁺¹U`. -/
noncomputable def epsGen : Gen → Mtw
  | tw 0 0 => u 0
  | ev 0 n => u (4 * n + 1)
  | _ => 0

/-- The augmentation on the total module. -/
noncomputable def epsT : Pt →ₗ[A1op] Mtw := Finsupp.linearCombination A1op epsGen

theorem epsT_single (g : Gen) (x : A1op) : epsT (single g x) = x • epsGen g := by simp [epsT]

/-- The contracting homotopy on the `F₂`-basis: `H g i` is the image of `E i · g`. -/
noncomputable def H : Gen → Idx → Pt
  | tw l 0 => ![0, single (tw l 1) (E 0), single (od l 0) (E 0), single (od l 0) (E 1),
      single (od l 0) (E 1) + single (tw l 1) (E 2), single (tw l 1) (E 4),
      single (od l 0) (E 3) + single (od l 0) (E 4), single (tw l 1) (E 6)]
  | tw l (n + 1) => ![0, single (tw l (n + 2)) (E 0), 0, single (tw l (n + 2)) (E 2), 0,
      single (tw l (n + 2)) (E 4), 0, single (tw l (n + 2)) (E 6)]
  | ev l 0 => ![0, 0, 0, single (od l 0) (E 2) + single (tw l 1) (E 4), 0, single (od l 0) (E 3),
      single (od l 1) (E 0), single (od l 1) (E 1)]
  | ev l (n + 1) => ![0, 0, 0, single (od l (n + 1)) (E 2), 0, single (od l (n + 1)) (E 4),
      single (od l (n + 2)) (E 0), single (od l (n + 2)) (E 1)]
  | od l 0 => ![0, 0, 0, 0, 0, single (tw (l + 1) 0) (E 0), single (ev (l + 1) 0) (E 0),
      single (ev (l + 1) 0) (E 1)]
  | od l (n + 1) => ![0, 0, 0, single (ev (l + 1) n) (E 2), 0, single (ev (l + 1) n) (E 4),
      single (ev (l + 1) (n + 1)) (E 0), single (ev (l + 1) (n + 1)) (E 1)]

noncomputable def hGen (g : Gen) : A1op →ₗ[F2] Pt :=
  ∑ i, ((LinearMap.proj i).comp coordA).smulRight (H g i)

theorem hGen_E (g : Gen) (i : Idx) : hGen g (E i) = H g i := by
  simp [hGen, coordA_E, Pi.single_apply]

/-- The contracting homotopy, `F₂`-linear. -/
noncomputable def h : Pt →ₗ[F2] Pt := Finsupp.lsum F2 hGen

theorem h_single_E (g : Gen) (i : Idx) : h (single g (E i)) = H g i := by simp [h, hGen_E]

/-- The section of the augmentation on the basis of `Mtw`. -/
noncomputable def secGen : ℕ → Pt
  | 0 => single (tw 0 0) (E 0)
  | m + 1 => single (ev 0 (m / 4)) ((![E 0, E 1, E 2, E 4] : Fin 4 → A1op) (res m))

/-- The section of the augmentation, `F₂`-linear. -/
noncomputable def sec : Mtw →ₗ[F2] Pt := (Finsupp.linearCombination F2 secGen : (ℕ →₀ F2) →ₗ[F2] Pt)

theorem sec_u (m : ℕ) : sec (u m) = secGen m := by
  change Finsupp.linearCombination F2 secGen (single m 1) = _
  simp

theorem secGen_0 : secGen 0 = single (tw 0 0) (E 0) := rfl

theorem secGen_succ (n : ℕ) (r : Fin 4) :
    secGen (4 * n + r.val + 1) = single (ev 0 n) ((![E 0, E 1, E 2, E 4] : Fin 4 → A1op) r) := by
  have h : (4 * n + r.val) / 4 = n := by omega
  rw [secGen, res_four, h]

theorem secGen_1 (n : ℕ) : secGen (4 * n + 1) = single (ev 0 n) (E 0) := secGen_succ n 0
theorem secGen_2 (n : ℕ) : secGen (4 * n + 2) = single (ev 0 n) (E 1) := secGen_succ n 1
theorem secGen_3 (n : ℕ) : secGen (4 * n + 3) = single (ev 0 n) (E 2) := secGen_succ n 2
theorem secGen_4 (n : ℕ) : secGen (4 * n + 4) = single (ev 0 n) (E 4) := secGen_succ n 3

theorem sec_E_smul_u_zero (i : Idx) :
    sec (E i • u 0) = (![single (tw 0 0) (E 0), 0, single (ev 0 0) (E 1), 0, 0, 0, 0, 0] :
      Fin 8 → Pt) i := by
  rw [E_smul_u_zero]
  fin_cases i <;> simp [sec_u, secGen_0, show secGen 2 = single (ev 0 0) (E 1) from secGen_2 0]

theorem sec_E_smul_u_one (n : ℕ) (i : Idx) :
    sec (E i • u (4 * n + 1)) = (![single (ev 0 n) (E 0), single (ev 0 n) (E 1),
      single (ev 0 n) (E 2), single (ev 0 n) (E 4), single (ev 0 n) (E 4), 0,
      single (ev 0 (n + 1)) (E 1), 0] : Fin 8 → Pt) i := by
  rw [E_smul_u_one]
  fin_cases i <;> simp [sec_u, secGen_1, secGen_2, secGen_3, secGen_4,
    show secGen (4 * n + 6) = single (ev 0 (n + 1)) (E 1) from secGen_2 (n + 1)]

theorem sec_eps_tw (i : Idx) :
    sec (E i • epsGen (tw 0 0)) = (![single (tw 0 0) (E 0), 0, single (ev 0 0) (E 1), 0, 0, 0, 0, 0] :
      Fin 8 → Pt) i := sec_E_smul_u_zero i

theorem sec_eps_ev (n : ℕ) (i : Idx) :
    sec (E i • epsGen (ev 0 n)) = (![single (ev 0 n) (E 0), single (ev 0 n) (E 1),
      single (ev 0 n) (E 2), single (ev 0 n) (E 4), single (ev 0 n) (E 4), 0,
      single (ev 0 (n + 1)) (E 1), 0] : Fin 8 → Pt) i := sec_E_smul_u_one n i

theorem epsGen_tw_n (n : ℕ) : epsGen (tw 0 (n + 1)) = 0 := rfl
theorem epsGen_tw_l (l n : ℕ) : epsGen (tw (l + 1) n) = 0 := rfl
theorem epsGen_ev_l (l n : ℕ) : epsGen (ev (l + 1) n) = 0 := rfl
theorem epsGen_od (l n : ℕ) : epsGen (od l n) = 0 := rfl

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
  ((simp [h_single_E, d_single, H, dGen, epsT_single, sec_eps_tw,
      sec_eps_ev, epsGen_tw_n, epsGen_tw_l, epsGen_ev_l, epsGen_od, smul_add, Finsupp.smul_single, single_add, Nat.add_assoc]) <;>
   (simp only [add_assoc_Pt, add_left_comm_Pt, add_comm_Pt, add_self_Pt, add_self_left_Pt,
      add_zero, zero_add])))

/-- The homotopy identity at the basis element `E i · g`. -/
def HomotopyAt (g : Gen) (i : Idx) : Prop :=
  d (h (single g (E i))) + h (d (single g (E i))) + sec (epsT (single g (E i))) = single g (E i)

theorem homotopy_tw_zero_0 (i : Idx) : HomotopyAt (tw 0 0) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_tw_zero_1 (i : Idx) : HomotopyAt (tw 0 1) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_tw_zero_ge2 (n : ℕ) (i : Idx) : HomotopyAt (tw 0 (n + 2)) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_tw_succ_0 (l : ℕ) (i : Idx) : HomotopyAt (tw (l + 1) 0) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_tw_succ_1 (l : ℕ) (i : Idx) : HomotopyAt (tw (l + 1) 1) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_tw_succ_ge2 (l : ℕ) (n : ℕ) (i : Idx) : HomotopyAt (tw (l + 1) (n + 2)) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_ev_zero_0 (i : Idx) : HomotopyAt (ev 0 0) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_ev_zero_1 (i : Idx) : HomotopyAt (ev 0 1) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_ev_zero_ge2 (n : ℕ) (i : Idx) : HomotopyAt (ev 0 (n + 2)) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_ev_succ_0 (l : ℕ) (i : Idx) : HomotopyAt (ev (l + 1) 0) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_ev_succ_1 (l : ℕ) (i : Idx) : HomotopyAt (ev (l + 1) 1) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_ev_succ_ge2 (l : ℕ) (n : ℕ) (i : Idx) : HomotopyAt (ev (l + 1) (n + 2)) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_od_zero_0 (i : Idx) : HomotopyAt (od 0 0) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_od_zero_1 (i : Idx) : HomotopyAt (od 0 1) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_od_zero_ge2 (n : ℕ) (i : Idx) : HomotopyAt (od 0 (n + 2)) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_od_succ_0 (l : ℕ) (i : Idx) : HomotopyAt (od (l + 1) 0) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_od_succ_1 (l : ℕ) (i : Idx) : HomotopyAt (od (l + 1) 1) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

theorem homotopy_od_succ_ge2 (l : ℕ) (n : ℕ) (i : Idx) : HomotopyAt (od (l + 1) (n + 2)) i := by
  unfold HomotopyAt; fin_cases i <;> z4_case

/-- The homotopy identity on a basis element. -/
theorem homotopy_E (g : Gen) (i : Idx) : HomotopyAt g i := by
  cases g with
  | tw l n =>
    rcases l with _ | l <;> rcases n with _ | _ | n
    · exact homotopy_tw_zero_0 i
    · exact homotopy_tw_zero_1 i
    · exact homotopy_tw_zero_ge2 n i
    · exact homotopy_tw_succ_0 l i
    · exact homotopy_tw_succ_1 l i
    · exact homotopy_tw_succ_ge2 l n i
  | ev l n =>
    rcases l with _ | l <;> rcases n with _ | _ | n
    · exact homotopy_ev_zero_0 i
    · exact homotopy_ev_zero_1 i
    · exact homotopy_ev_zero_ge2 n i
    · exact homotopy_ev_succ_0 l i
    · exact homotopy_ev_succ_1 l i
    · exact homotopy_ev_succ_ge2 l n i
  | od l n =>
    rcases l with _ | l <;> rcases n with _ | _ | n
    · exact homotopy_od_zero_0 i
    · exact homotopy_od_zero_1 i
    · exact homotopy_od_zero_ge2 n i
    · exact homotopy_od_succ_0 l i
    · exact homotopy_od_succ_1 l i
    · exact homotopy_od_succ_ge2 l n i

end SKEFTHawking.A1.SpinZ4
