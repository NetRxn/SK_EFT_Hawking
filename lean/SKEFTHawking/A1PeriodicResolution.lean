import SKEFTHawking.A1ModuleCat

/-!
# A free resolution of `F₂` over the opposite of `A(1)`, exact in every degree

A free resolution of the trivial module over the opposite of `A(1)` (the convention of
`A1ModuleCat`), written in closed form in every homological degree, with a closed-form
`F₂`-linear contracting homotopy. Exactness in all degrees follows from one identity,
`d ∘ h + h ∘ d = 1 + η ∘ ε`, which is checked on finitely many generator patterns.

## Generators

For `k, n ≥ 0`: `bᵏxₙ` in degree `4k + n`, `bᵏy` in degree `4k + 1`, `bᵏz` in degree `4k + 2`,
`bᵏwₙ` in degree `4k + n + 3`. In the known description of the cohomology of `A(1)` they are the
places of the monomials `bᵏh₀ⁿ`, `bᵏh₁`, `bᵏh₁²`, `bᵏh₀ⁿa`. No product structure is defined or
proved here; the names only index free generators.

## Results

* `d`, `dGen`: the differential, linear over the algebra by construction; `d_comp_d : d ∘ₗ d = 0`.
* `h`, `H`: the contracting homotopy; `homotopy : d (h p) + h (d p) = p + epsT p • unit`.
* `Pdeg s`: the free module on the generators of degree `s`; `d_mem_Pdeg`, `h_mem_Pdeg`.
* `exact_succ`, `exact_zero`: every cycle of degree `s + 1` is a boundary from degree `s + 2`, and
  every element of degree `0` killed by the augmentation is a boundary, for every `s`.
* `epsT_d`: the augmentation vanishes on boundaries.

## Scope

In the basis `E` the opposite algebra `A1op` has the standard Milnor product (`E 1 * E 2 = E 3`, that
is `Sq¹Sq² = Sq³`), because the matrix product of `A1sub` is the reverse one. So `A1op` is `A(1)` in the
usual convention.

Ungraded: the internal degree of the Steenrod algebra is not tracked. The generator pattern
repeats with period four in `k`, but no periodicity map or isomorphism is constructed. The differential and the
homotopy were found by an exact computation outside Lean; nothing here depends on that
computation, since both are definitions and every identity about them is proved below.
-/

namespace SKEFTHawking.A1.Periodic

open SKEFTHawking.A1 Finsupp

-- The case tactics below run one simp set over many generator patterns, so in each case some
-- lemmas of the set are unused.
set_option linter.unusedSimpArgs false

/-- The four families of free generators. -/
inductive Typ
  | x (n : ℕ)
  | y
  | z
  | w (n : ℕ)
  deriving DecidableEq

/-- A generator `bᵏ·t`. -/
abbrev Gen := ℕ × Typ

/-- The total free module on all generators. -/
abbrev Pt := Gen →₀ A1op

/-- The Milnor basis of the opposite algebra. -/
def E (i : Idx) : A1op := MulOpposite.op (e i)

@[simp] theorem E_mul_0_0 : E 0 * E 0 = E 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 0 * Lmat 0 = Lmat 0
  decide

@[simp] theorem E_mul_0_1 : E 0 * E 1 = E 1 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 1 * Lmat 0 = Lmat 1
  decide

@[simp] theorem E_mul_0_2 : E 0 * E 2 = E 2 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 2 * Lmat 0 = Lmat 2
  decide

@[simp] theorem E_mul_0_3 : E 0 * E 3 = E 3 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 3 * Lmat 0 = Lmat 3
  decide

@[simp] theorem E_mul_0_4 : E 0 * E 4 = E 4 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 4 * Lmat 0 = Lmat 4
  decide

@[simp] theorem E_mul_0_5 : E 0 * E 5 = E 5 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 5 * Lmat 0 = Lmat 5
  decide

@[simp] theorem E_mul_0_6 : E 0 * E 6 = E 6 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 6 * Lmat 0 = Lmat 6
  decide

@[simp] theorem E_mul_0_7 : E 0 * E 7 = E 7 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 7 * Lmat 0 = Lmat 7
  decide

@[simp] theorem E_mul_1_0 : E 1 * E 0 = E 1 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 0 * Lmat 1 = Lmat 1
  decide

@[simp] theorem E_mul_1_1 : E 1 * E 1 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 1 * Lmat 1 = 0
  decide

@[simp] theorem E_mul_1_2 : E 1 * E 2 = E 3 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 2 * Lmat 1 = Lmat 3
  decide

@[simp] theorem E_mul_1_3 : E 1 * E 3 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 3 * Lmat 1 = 0
  decide

@[simp] theorem E_mul_1_4 : E 1 * E 4 = E 5 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 4 * Lmat 1 = Lmat 5
  decide

@[simp] theorem E_mul_1_5 : E 1 * E 5 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 5 * Lmat 1 = 0
  decide

@[simp] theorem E_mul_1_6 : E 1 * E 6 = E 7 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 6 * Lmat 1 = Lmat 7
  decide

@[simp] theorem E_mul_1_7 : E 1 * E 7 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 7 * Lmat 1 = 0
  decide

@[simp] theorem E_mul_2_0 : E 2 * E 0 = E 2 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 0 * Lmat 2 = Lmat 2
  decide

@[simp] theorem E_mul_2_1 : E 2 * E 1 = E 3 + E 4 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 1 * Lmat 2 = Lmat 3 + Lmat 4
  decide

@[simp] theorem E_mul_2_2 : E 2 * E 2 = E 5 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 2 * Lmat 2 = Lmat 5
  decide

@[simp] theorem E_mul_2_3 : E 2 * E 3 = E 6 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 3 * Lmat 2 = Lmat 6
  decide

@[simp] theorem E_mul_2_4 : E 2 * E 4 = E 6 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 4 * Lmat 2 = Lmat 6
  decide

@[simp] theorem E_mul_2_5 : E 2 * E 5 = E 7 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 5 * Lmat 2 = Lmat 7
  decide

@[simp] theorem E_mul_2_6 : E 2 * E 6 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 6 * Lmat 2 = 0
  decide

@[simp] theorem E_mul_2_7 : E 2 * E 7 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 7 * Lmat 2 = 0
  decide

@[simp] theorem E_mul_3_0 : E 3 * E 0 = E 3 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 0 * Lmat 3 = Lmat 3
  decide

@[simp] theorem E_mul_3_1 : E 3 * E 1 = E 5 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 1 * Lmat 3 = Lmat 5
  decide

@[simp] theorem E_mul_3_2 : E 3 * E 2 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 2 * Lmat 3 = 0
  decide

@[simp] theorem E_mul_3_3 : E 3 * E 3 = E 7 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 3 * Lmat 3 = Lmat 7
  decide

@[simp] theorem E_mul_3_4 : E 3 * E 4 = E 7 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 4 * Lmat 3 = Lmat 7
  decide

@[simp] theorem E_mul_3_5 : E 3 * E 5 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 5 * Lmat 3 = 0
  decide

@[simp] theorem E_mul_3_6 : E 3 * E 6 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 6 * Lmat 3 = 0
  decide

@[simp] theorem E_mul_3_7 : E 3 * E 7 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 7 * Lmat 3 = 0
  decide

@[simp] theorem E_mul_4_0 : E 4 * E 0 = E 4 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 0 * Lmat 4 = Lmat 4
  decide

@[simp] theorem E_mul_4_1 : E 4 * E 1 = E 5 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 1 * Lmat 4 = Lmat 5
  decide

@[simp] theorem E_mul_4_2 : E 4 * E 2 = E 6 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 2 * Lmat 4 = Lmat 6
  decide

@[simp] theorem E_mul_4_3 : E 4 * E 3 = E 7 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 3 * Lmat 4 = Lmat 7
  decide

@[simp] theorem E_mul_4_4 : E 4 * E 4 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 4 * Lmat 4 = 0
  decide

@[simp] theorem E_mul_4_5 : E 4 * E 5 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 5 * Lmat 4 = 0
  decide

@[simp] theorem E_mul_4_6 : E 4 * E 6 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 6 * Lmat 4 = 0
  decide

@[simp] theorem E_mul_4_7 : E 4 * E 7 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 7 * Lmat 4 = 0
  decide

@[simp] theorem E_mul_5_0 : E 5 * E 0 = E 5 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 0 * Lmat 5 = Lmat 5
  decide

@[simp] theorem E_mul_5_1 : E 5 * E 1 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 1 * Lmat 5 = 0
  decide

@[simp] theorem E_mul_5_2 : E 5 * E 2 = E 7 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 2 * Lmat 5 = Lmat 7
  decide

@[simp] theorem E_mul_5_3 : E 5 * E 3 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 3 * Lmat 5 = 0
  decide

@[simp] theorem E_mul_5_4 : E 5 * E 4 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 4 * Lmat 5 = 0
  decide

@[simp] theorem E_mul_5_5 : E 5 * E 5 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 5 * Lmat 5 = 0
  decide

@[simp] theorem E_mul_5_6 : E 5 * E 6 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 6 * Lmat 5 = 0
  decide

@[simp] theorem E_mul_5_7 : E 5 * E 7 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 7 * Lmat 5 = 0
  decide

@[simp] theorem E_mul_6_0 : E 6 * E 0 = E 6 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 0 * Lmat 6 = Lmat 6
  decide

@[simp] theorem E_mul_6_1 : E 6 * E 1 = E 7 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 1 * Lmat 6 = Lmat 7
  decide

@[simp] theorem E_mul_6_2 : E 6 * E 2 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 2 * Lmat 6 = 0
  decide

@[simp] theorem E_mul_6_3 : E 6 * E 3 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 3 * Lmat 6 = 0
  decide

@[simp] theorem E_mul_6_4 : E 6 * E 4 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 4 * Lmat 6 = 0
  decide

@[simp] theorem E_mul_6_5 : E 6 * E 5 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 5 * Lmat 6 = 0
  decide

@[simp] theorem E_mul_6_6 : E 6 * E 6 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 6 * Lmat 6 = 0
  decide

@[simp] theorem E_mul_6_7 : E 6 * E 7 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 7 * Lmat 6 = 0
  decide

@[simp] theorem E_mul_7_0 : E 7 * E 0 = E 7 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 0 * Lmat 7 = Lmat 7
  decide

@[simp] theorem E_mul_7_1 : E 7 * E 1 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 1 * Lmat 7 = 0
  decide

@[simp] theorem E_mul_7_2 : E 7 * E 2 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 2 * Lmat 7 = 0
  decide

@[simp] theorem E_mul_7_3 : E 7 * E 3 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 3 * Lmat 7 = 0
  decide

@[simp] theorem E_mul_7_4 : E 7 * E 4 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 4 * Lmat 7 = 0
  decide

@[simp] theorem E_mul_7_5 : E 7 * E 5 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 5 * Lmat 7 = 0
  decide

@[simp] theorem E_mul_7_6 : E 7 * E 6 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 6 * Lmat 7 = 0
  decide

@[simp] theorem E_mul_7_7 : E 7 * E 7 = 0 := by
  apply MulOpposite.unop_injective; apply Subtype.ext
  show Lmat 7 * Lmat 7 = 0
  decide

open Typ

/-- The term of the differential that lowers `k`: `bᵏ⁺¹xₙ ↦ T·bᵏwₙ`. -/
noncomputable def corr : ℕ → ℕ → Pt
  | 0, _ => 0
  | k + 1, n => single (k, w n) (E 6)

/-- The differential on generators. -/
noncomputable def dGen : Gen → Pt
  | (k, x 0) => corr k 0
  | (k, x (n + 1)) => single (k, x n) (E 1) + corr k (n + 1)
  | (k, y) => single (k, x 0) (E 2)
  | (k, z) => single (k, y) (E 2) + single (k, x 1) (E 4)
  | (k, w 0) => single (k, z) (E 3) + single (k, x 2) (E 6)
  | (k, w (n + 1)) => single (k, w n) (E 1) + single (k, x (n + 3)) (E 6)

/-- The differential, `A(1)ᵒᵖ`-linear by construction. -/
noncomputable def d : Pt →ₗ[A1op] Pt := Finsupp.linearCombination A1op dGen

theorem d_single (g : Gen) (a : A1op) : d (single g a) = a • dGen g := by
  simp [d]

/-- The contracting homotopy on the `F₂`-basis: `H g i` is the image of `E i · g`. -/
noncomputable def H : Gen → Idx → Pt
  | (k, x 0) => ![0, single (k, x 1) (E 0), single (k, y) (E 0), single (k, y) (E 1),
      single (k, x 1) (E 2) + single (k, y) (E 1), single (k, y) (E 2), single (k, y) (E 4),
      single (k, y) (E 5)]
  | (k, x 1) => ![0, single (k, x 2) (E 0), 0, single (k, x 2) (E 2) + single (k, z) (E 0),
      single (k, z) (E 0), single (k, x 2) (E 4), single (k, z) (E 2), single (k, x 2) (E 6)]
  | (k, x (n + 2)) => ![0, single (k, x (n + 3)) (E 0), 0, single (k, x (n + 3)) (E 2), 0,
      single (k, x (n + 3)) (E 4), 0, single (k, x (n + 3)) (E 6)]
  | (k, y) => ![0, 0, 0, single (k, x 2) (E 4) + single (k, z) (E 1), 0, 0, single (k, z) (E 4),
      single (k, z) (E 5)]
  | (k, z) => ![0, 0, 0, single (k, w 0) (E 0), 0, 0, single (k, w 0) (E 2),
      single (k, w 0) (E 4)]
  | (k, w 0) => ![0, single (k, w 1) (E 0), 0, single (k, w 1) (E 2), 0, single (k, w 1) (E 4),
      single (k + 1, x 0) (E 0), single (k, w 1) (E 6)]
  | (k, w (n + 1)) => ![0, single (k, w (n + 2)) (E 0), 0, single (k, w (n + 2)) (E 2), 0,
      single (k, w (n + 2)) (E 4), 0, single (k, w (n + 2)) (E 6)]

/-- Milnor coordinates on the opposite algebra. -/
noncomputable def coordA : A1op →ₗ[F2] (Idx → F2) :=
  A1equiv.toLinearMap ∘ₗ (MulOpposite.opLinearEquiv F2 (M := A1sub)).symm.toLinearMap

theorem coordA_E (i : Idx) : coordA (E i) = Pi.single i 1 := by
  funext k
  show Lmat i k 0 = _
  rw [Lmat_col0, Pi.single_apply]

noncomputable def hGen (g : Gen) : A1op →ₗ[F2] Pt :=
  ∑ i, ((LinearMap.proj i).comp coordA).smulRight (H g i)

theorem hGen_E (g : Gen) (i : Idx) : hGen g (E i) = H g i := by
  simp [hGen, coordA_E, Pi.single_apply]

/-- The contracting homotopy, `F₂`-linear. -/
noncomputable def h : Pt →ₗ[F2] Pt := Finsupp.lsum F2 hGen

theorem h_single_E (g : Gen) (i : Idx) : h (single g (E i)) = H g i := by
  simp [h, hGen_E]

theorem add_self_Pt (a : Pt) : a + a = 0 := by
  ext g
  exact CharTwo.add_self_eq_zero (R := A1op) (a g)

theorem add_self_left_Pt (a b : Pt) : a + (a + b) = b := by
  rw [← add_assoc, add_self_Pt, zero_add]

theorem add_assoc_Pt (a b c : Pt) : a + b + c = a + (b + c) := add_assoc a b c

theorem add_comm_Pt (a b : Pt) : a + b = b + a := add_comm a b

theorem add_left_comm_Pt (a b c : Pt) : a + (b + c) = b + (a + c) := add_left_comm a b c

/-- The augmentation on the total module: the coefficient of the unit at the generator `x₀`. -/
noncomputable def epsT : Pt →ₗ[F2] F2 :=
  ((LinearMap.proj 0).comp coordA).comp (Finsupp.lapply (0, x 0))

/-- The unit generator `1·x₀`. -/
noncomputable def unit : Pt := single (0, x 0) (E 0)

theorem epsT_single (g : Gen) (a : A1op) :
    epsT (single g a) = if g = (0, x 0) then coordA a 0 else 0 := by
  simp only [epsT, LinearMap.comp_apply, Finsupp.lapply_apply, LinearMap.proj_apply,
    Finsupp.single_apply]
  by_cases hg : g = (0, x 0)
  · simp [hg]
  · simp [hg, Ne.symm hg]

/-- Evaluate one basis case of an identity between `d`, `h` and explicit sums of generators. -/
macro "a1_basis_case" : tactic => `(tactic|
  ((simp [h_single_E, d_single, H, dGen, corr, unit, epsT_single, coordA_E, smul_add,
      Finsupp.smul_single, single_add, Nat.add_assoc]) <;>
   (simp only [add_assoc_Pt, add_left_comm_Pt, add_comm_Pt, add_self_Pt, add_self_left_Pt,
      add_zero, zero_add])))

theorem homotopy_x_zero_0 (i : Idx) :
    d (h (single (0, x 0) (E i))) + h (d (single (0, x 0) (E i)))
      = single (0, x 0) (E i) + epsT (single (0, x 0) (E i)) • unit := by
  fin_cases i <;> a1_basis_case

theorem homotopy_x_zero_1 (i : Idx) :
    d (h (single (0, x 1) (E i))) + h (d (single (0, x 1) (E i)))
      = single (0, x 1) (E i) + epsT (single (0, x 1) (E i)) • unit := by
  fin_cases i <;> a1_basis_case

theorem homotopy_x_zero_2 (i : Idx) :
    d (h (single (0, x 2) (E i))) + h (d (single (0, x 2) (E i)))
      = single (0, x 2) (E i) + epsT (single (0, x 2) (E i)) • unit := by
  fin_cases i <;> a1_basis_case

theorem homotopy_x_zero_ge3 (n : ℕ) (i : Idx) :
    d (h (single (0, x (n + 3)) (E i))) + h (d (single (0, x (n + 3)) (E i)))
      = single (0, x (n + 3)) (E i) + epsT (single (0, x (n + 3)) (E i)) • unit := by
  fin_cases i <;> a1_basis_case

theorem homotopy_x_succ_0 (k : ℕ) (i : Idx) :
    d (h (single (k + 1, x 0) (E i))) + h (d (single (k + 1, x 0) (E i)))
      = single (k + 1, x 0) (E i) + epsT (single (k + 1, x 0) (E i)) • unit := by
  fin_cases i <;> a1_basis_case

theorem homotopy_x_succ_1 (k : ℕ) (i : Idx) :
    d (h (single (k + 1, x 1) (E i))) + h (d (single (k + 1, x 1) (E i)))
      = single (k + 1, x 1) (E i) + epsT (single (k + 1, x 1) (E i)) • unit := by
  fin_cases i <;> a1_basis_case

theorem homotopy_x_succ_2 (k : ℕ) (i : Idx) :
    d (h (single (k + 1, x 2) (E i))) + h (d (single (k + 1, x 2) (E i)))
      = single (k + 1, x 2) (E i) + epsT (single (k + 1, x 2) (E i)) • unit := by
  fin_cases i <;> a1_basis_case

theorem homotopy_x_succ_ge3 (k : ℕ) (n : ℕ) (i : Idx) :
    d (h (single (k + 1, x (n + 3)) (E i))) + h (d (single (k + 1, x (n + 3)) (E i)))
      = single (k + 1, x (n + 3)) (E i) + epsT (single (k + 1, x (n + 3)) (E i)) • unit := by
  fin_cases i <;> a1_basis_case

theorem homotopy_x (k n : ℕ) (i : Idx) :
    d (h (single (k, x n) (E i))) + h (d (single (k, x n) (E i)))
      = single (k, x n) (E i) + epsT (single (k, x n) (E i)) • unit := by
  rcases k with _ | k <;> rcases n with _ | _ | _ | n
  · exact homotopy_x_zero_0 i
  · exact homotopy_x_zero_1 i
  · exact homotopy_x_zero_2 i
  · exact homotopy_x_zero_ge3 n i
  · exact homotopy_x_succ_0 k i
  · exact homotopy_x_succ_1 k i
  · exact homotopy_x_succ_2 k i
  · exact homotopy_x_succ_ge3 k n i

theorem homotopy_y (k : ℕ) (i : Idx) :
    d (h (single (k, y) (E i))) + h (d (single (k, y) (E i)))
      = single (k, y) (E i) + epsT (single (k, y) (E i)) • unit := by
  rcases k with _ | k <;> fin_cases i <;> a1_basis_case

theorem homotopy_z (k : ℕ) (i : Idx) :
    d (h (single (k, z) (E i))) + h (d (single (k, z) (E i)))
      = single (k, z) (E i) + epsT (single (k, z) (E i)) • unit := by
  rcases k with _ | k <;> fin_cases i <;> a1_basis_case

theorem homotopy_w_zero_0 (i : Idx) :
    d (h (single (0, w 0) (E i))) + h (d (single (0, w 0) (E i)))
      = single (0, w 0) (E i) + epsT (single (0, w 0) (E i)) • unit := by
  fin_cases i <;> a1_basis_case

theorem homotopy_w_zero_1 (i : Idx) :
    d (h (single (0, w 1) (E i))) + h (d (single (0, w 1) (E i)))
      = single (0, w 1) (E i) + epsT (single (0, w 1) (E i)) • unit := by
  fin_cases i <;> a1_basis_case

theorem homotopy_w_zero_2 (i : Idx) :
    d (h (single (0, w 2) (E i))) + h (d (single (0, w 2) (E i)))
      = single (0, w 2) (E i) + epsT (single (0, w 2) (E i)) • unit := by
  fin_cases i <;> a1_basis_case

theorem homotopy_w_zero_ge3 (n : ℕ) (i : Idx) :
    d (h (single (0, w (n + 3)) (E i))) + h (d (single (0, w (n + 3)) (E i)))
      = single (0, w (n + 3)) (E i) + epsT (single (0, w (n + 3)) (E i)) • unit := by
  fin_cases i <;> a1_basis_case

theorem homotopy_w_succ_0 (k : ℕ) (i : Idx) :
    d (h (single (k + 1, w 0) (E i))) + h (d (single (k + 1, w 0) (E i)))
      = single (k + 1, w 0) (E i) + epsT (single (k + 1, w 0) (E i)) • unit := by
  fin_cases i <;> a1_basis_case

theorem homotopy_w_succ_1 (k : ℕ) (i : Idx) :
    d (h (single (k + 1, w 1) (E i))) + h (d (single (k + 1, w 1) (E i)))
      = single (k + 1, w 1) (E i) + epsT (single (k + 1, w 1) (E i)) • unit := by
  fin_cases i <;> a1_basis_case

theorem homotopy_w_succ_2 (k : ℕ) (i : Idx) :
    d (h (single (k + 1, w 2) (E i))) + h (d (single (k + 1, w 2) (E i)))
      = single (k + 1, w 2) (E i) + epsT (single (k + 1, w 2) (E i)) • unit := by
  fin_cases i <;> a1_basis_case

theorem homotopy_w_succ_ge3 (k : ℕ) (n : ℕ) (i : Idx) :
    d (h (single (k + 1, w (n + 3)) (E i))) + h (d (single (k + 1, w (n + 3)) (E i)))
      = single (k + 1, w (n + 3)) (E i) + epsT (single (k + 1, w (n + 3)) (E i)) • unit := by
  fin_cases i <;> a1_basis_case

theorem homotopy_w (k n : ℕ) (i : Idx) :
    d (h (single (k, w n) (E i))) + h (d (single (k, w n) (E i)))
      = single (k, w n) (E i) + epsT (single (k, w n) (E i)) • unit := by
  rcases k with _ | k <;> rcases n with _ | _ | _ | n
  · exact homotopy_w_zero_0 i
  · exact homotopy_w_zero_1 i
  · exact homotopy_w_zero_2 i
  · exact homotopy_w_zero_ge3 n i
  · exact homotopy_w_succ_0 k i
  · exact homotopy_w_succ_1 k i
  · exact homotopy_w_succ_2 k i
  · exact homotopy_w_succ_ge3 k n i

theorem span_E_top : Submodule.span F2 (Set.range E) = ⊤ := by
  have key := congrArg (Submodule.map (MulOpposite.opLinearEquiv F2 (M := A1sub)).toLinearMap)
    span_e_top
  rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.2 (LinearEquiv.surjective _),
    ← Set.range_comp] at key
  exact key

/-- The homotopy identity on a basis element. -/
theorem homotopy_E (g : Gen) (i : Idx) :
    d (h (single g (E i))) + h (d (single g (E i)))
      = single g (E i) + epsT (single g (E i)) • unit := by
  obtain ⟨k, t⟩ := g
  cases t with
  | x n => exact homotopy_x k n i
  | y => exact homotopy_y k i
  | z => exact homotopy_z k i
  | w n => exact homotopy_w k n i

/-- An additive property that holds on the `F₂`-basis `E i · g` holds everywhere. -/
theorem basis_induction {Q : Pt → Prop} (h0 : Q 0) (hadd : ∀ p q, Q p → Q q → Q (p + q))
    (hE : ∀ g i, Q (single g (E i))) (p : Pt) : Q p := by
  induction p using Finsupp.induction_linear with
  | zero => exact h0
  | add p q hp hq => exact hadd p q hp hq
  | single g a =>
    have ha : a ∈ Submodule.span F2 (Set.range E) := by rw [span_E_top]; trivial
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨i, rfl⟩ := ha; exact hE g i
    | zero => rw [single_zero]; exact h0
    | add a b _ _ ha hb => rw [single_add]; exact hadd _ _ ha hb
    | smul c a _ ha =>
      have hc : c = 0 ∨ c = 1 := by revert c; decide
      rcases hc with rfl | rfl
      · rw [zero_smul, single_zero]; exact h0
      · rw [one_smul]; exact ha

/-- **The contracting homotopy.** `d ∘ h + h ∘ d = 1 + η ∘ ε` on the whole resolution. -/
theorem homotopy (p : Pt) : d (h p) + h (d p) = p + epsT p • unit := by
  refine basis_induction (Q := fun p => d (h p) + h (d p) = p + epsT p • unit) (by simp)
    (fun p q hp hq => ?_) homotopy_E p
  rw [map_add, map_add, map_add, map_add, map_add, add_smul, add_add_add_comm, hp, hq,
    add_add_add_comm]

/-! ## `d² = 0` and the augmentation -/

macro "a1_gen_case" : tactic => `(tactic|
  ((simp [d_single, dGen, corr, epsT_single, coordA_E, smul_add, Finsupp.smul_single, single_add,
      Nat.add_assoc]) <;>
   (simp only [add_assoc_Pt, add_left_comm_Pt, add_comm_Pt, add_self_Pt, add_self_left_Pt,
      add_zero, zero_add])))

theorem d_dGen (g : Gen) : d (dGen g) = 0 := by
  obtain ⟨k, t⟩ := g
  rcases k with _ | k <;> cases t with
  | x n => rcases n with _ | _ | _ | n <;> a1_gen_case
  | y => a1_gen_case
  | z => a1_gen_case
  | w n => rcases n with _ | _ | _ | n <;> a1_gen_case

/-- **`d² = 0`.** -/
theorem d_comp_d : d ∘ₗ d = 0 := by
  apply Finsupp.lhom_ext'
  intro g
  apply LinearMap.ext_ring
  simp [d_single, d_dGen]

theorem d_d (p : Pt) : d (d p) = 0 := LinearMap.congr_fun d_comp_d p

/-- The augmentation vanishes on boundaries, on the basis. -/
theorem epsT_d_E (g : Gen) (i : Idx) : epsT (d (single g (E i))) = 0 := by
  obtain ⟨k, t⟩ := g
  rcases k with _ | k <;> cases t with
  | x n => rcases n with _ | _ | _ | n <;> fin_cases i <;>
      simp [d_single, dGen, corr, epsT_single, coordA_E, smul_add, Finsupp.smul_single, single_add]
  | y => fin_cases i <;>
      simp [d_single, dGen, corr, epsT_single, coordA_E, smul_add, Finsupp.smul_single, single_add]
  | z => fin_cases i <;>
      simp [d_single, dGen, corr, epsT_single, coordA_E, smul_add, Finsupp.smul_single, single_add]
  | w n => rcases n with _ | _ | _ | n <;> fin_cases i <;>
      simp [d_single, dGen, corr, epsT_single, coordA_E, smul_add, Finsupp.smul_single, single_add]

/-- **The augmentation vanishes on boundaries.** -/
theorem epsT_d (p : Pt) : epsT (d p) = 0 := by
  refine basis_induction (Q := fun p => epsT (d p) = 0) (by simp) (fun p q hp hq => ?_) epsT_d_E p
  rw [map_add, map_add, hp, hq, add_zero]

/-! ## Homological degree -/

/-- The homological degree of a generator. -/
def sdeg : Gen → ℕ
  | (k, x n) => 4 * k + n
  | (k, y) => 4 * k + 1
  | (k, z) => 4 * k + 2
  | (k, w n) => 4 * k + n + 3

/-- The free module `P s` on the generators of homological degree `s`, as a submodule of the
total module. -/
noncomputable def Pdeg (s : ℕ) : Submodule A1op Pt :=
  Finsupp.supported A1op A1op {g | sdeg g = s}

theorem single_mem_Pdeg {g : Gen} {s : ℕ} (hg : sdeg g = s) (a : A1op) :
    single g a ∈ Pdeg s :=
  Finsupp.single_mem_supported A1op a hg

theorem F2_smul_mem_Pdeg {s : ℕ} (c : F2) {p : Pt} (hp : p ∈ Pdeg s) : c • p ∈ Pdeg s := by
  have hc : c = 0 ∨ c = 1 := by revert c; decide
  rcases hc with rfl | rfl
  · rw [zero_smul]; exact zero_mem _
  · rw [one_smul]; exact hp

theorem dGen_mem (g : Gen) (s : ℕ) (hg : sdeg g = s + 1) : dGen g ∈ Pdeg s := by
  obtain ⟨k, t⟩ := g
  rcases k with _ | k <;> cases t with
  | x n =>
    rcases n with _ | n <;> simp only [dGen, corr, sdeg] at hg ⊢ <;>
    first
      | exact zero_mem _
      | exact single_mem_Pdeg (by simp only [sdeg]; omega) _
      | exact add_mem (single_mem_Pdeg (by simp only [sdeg]; omega) _) (zero_mem _)
      | exact add_mem (single_mem_Pdeg (by simp only [sdeg]; omega) _)
          (single_mem_Pdeg (by simp only [sdeg]; omega) _)
  | y => simp only [dGen, sdeg] at hg ⊢; exact single_mem_Pdeg (by simp only [sdeg]; omega) _
  | z =>
    simp only [dGen, sdeg] at hg ⊢
    exact add_mem (single_mem_Pdeg (by simp only [sdeg]; omega) _)
      (single_mem_Pdeg (by simp only [sdeg]; omega) _)
  | w n =>
    rcases n with _ | n <;> simp only [dGen, sdeg] at hg ⊢ <;>
    exact add_mem (single_mem_Pdeg (by simp only [sdeg]; omega) _)
      (single_mem_Pdeg (by simp only [sdeg]; omega) _)

/-- `d` lowers the homological degree by one. -/
theorem d_mem_Pdeg {s : ℕ} {p : Pt} (hp : p ∈ Pdeg (s + 1)) : d p ∈ Pdeg s := by
  rw [d, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ (dGen_mem g s ?_)
  exact (Finsupp.mem_supported A1op p).1 hp hg

/-- Membership of an explicit sum of at most two generators in a degree piece. -/
macro "a1_deg_mem" : tactic => `(tactic|
  first
    | exact zero_mem _
    | (apply single_mem_Pdeg; simp [sdeg] <;> omega)
    | (apply add_mem <;> (apply single_mem_Pdeg; simp [sdeg] <;> omega)))

theorem H_mem (g : Gen) (i : Idx) : H g i ∈ Pdeg (sdeg g + 1) := by
  obtain ⟨k, t⟩ := g
  cases t with
  | x n => rcases n with _ | _ | n <;> fin_cases i <;> simp [H] <;> a1_deg_mem
  | y => fin_cases i <;> simp [H] <;> a1_deg_mem
  | z => fin_cases i <;> simp [H] <;> a1_deg_mem
  | w n => rcases n with _ | n <;> fin_cases i <;> simp [H] <;> a1_deg_mem

/-- `h` raises the homological degree by one. -/
theorem h_mem_Pdeg {s : ℕ} {p : Pt} (hp : p ∈ Pdeg s) : h p ∈ Pdeg (s + 1) := by
  rw [h, Finsupp.lsum_apply]
  refine Submodule.sum_mem _ fun g hg => ?_
  have hs : sdeg g = s := (Finsupp.mem_supported A1op p).1 hp hg
  subst hs
  simp only [hGen, LinearMap.sum_apply, LinearMap.smulRight_apply]
  exact Submodule.sum_mem _ fun i _ => F2_smul_mem_Pdeg _ (H_mem g i)

theorem epsT_eq_zero_of_mem_Pdeg {s : ℕ} {p : Pt} (hp : p ∈ Pdeg (s + 1)) : epsT p = 0 := by
  have h0 : p (0, x 0) = 0 := by
    by_contra hne
    have := (Finsupp.mem_supported A1op p).1 hp (Finsupp.mem_support_iff.2 hne)
    simp [sdeg] at this
  change coordA (p (0, x 0)) 0 = 0
  rw [h0, map_zero]
  rfl

/-! ## Exactness in every degree -/

/-- **Exactness in every positive degree.** A cycle of degree `s + 1` is the boundary of an
element of degree `s + 2`, for every `s`. -/
theorem exact_succ (s : ℕ) (p : Pt) (hp : p ∈ Pdeg (s + 1)) (hd : d p = 0) :
    ∃ q ∈ Pdeg (s + 2), d q = p := by
  refine ⟨h p, h_mem_Pdeg hp, ?_⟩
  have key := homotopy p
  rw [hd, map_zero, add_zero, epsT_eq_zero_of_mem_Pdeg hp, zero_smul, add_zero] at key
  exact key

/-- **Exactness at degree zero.** An element of degree `0` in the kernel of the augmentation is
a boundary. -/
theorem exact_zero (p : Pt) (hp : p ∈ Pdeg 0) (hε : epsT p = 0) :
    ∃ q ∈ Pdeg 1, d q = p := by
  refine ⟨h p, h_mem_Pdeg hp, ?_⟩
  have hd : d p = 0 := by
    rw [d, Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun g hg => ?_
    have hs : sdeg g = 0 := (Finsupp.mem_supported A1op p).1 hp hg
    obtain ⟨k, t⟩ := g
    have hk : k = 0 := by cases t <;> simp only [sdeg] at hs <;> omega
    subst hk
    cases t with
    | x n =>
      have hn : n = 0 := by simp only [sdeg] at hs; omega
      subst hn
      simp [dGen, corr]
    | y => simp [sdeg] at hs
    | z => simp [sdeg] at hs
    | w n => simp only [sdeg] at hs; omega
  have key := homotopy p
  rw [hd, map_zero, add_zero, hε, zero_smul, add_zero] at key
  exact key

end SKEFTHawking.A1.Periodic
