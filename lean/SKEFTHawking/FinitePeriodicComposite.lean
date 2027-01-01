import SKEFTHawking.EffectiveModuli

/-!
# Hashin-Shtrikman and Wiener bounds on a finite periodic grid

The cells of the grid are `Fin d → ZMod n`, and `∂_a φ (x) = φ (x + e_a) - φ x` is the forward
difference. A phase arrangement is a set `S` of cells with volume fraction `f`. The coefficient is
`ε = εi` on `S` and `ε = εh` elsewhere, with `0 < εh < εi`. The effective quadratic form is
`E·ε*E = min_φ ⟨ε |E + ∇φ|²⟩`, where `⟨·⟩` is the mean over the cells.

* `isLeast_effective`: the minimum is attained, for every nonnegative coefficient.
* `effectiveMatrix`, `effectiveMatrix_isSymm`, `effective_eq_effectiveMatrix`: the form is that of
  the symmetric matrix obtained from it by polarization, and this matrix is the only symmetric one
  (`eq_effectiveMatrix`).
* `effectiveMatrix_posSemidef`, `effectiveMatrix_posDef`: this matrix is positive semidefinite for a
  nonnegative coefficient and positive definite for a positive one.
* `isGreatest_dual`: for every arrangement, the maximum over `ψ` of
  `Σ_a (2⟨χ ∂_a ψ_a⟩ - ⟨|∇ψ_a|²⟩)` is `f (1 - f)`, where `χ` is the indicator of `S`.
* `grid_hashinShtrikman`: the average of `e_a·ε*e_a` over the `d` coordinate directions lies between
  `εh + f / (1/(εi - εh) + (1 - f)/(d εh))` and `εi + (1 - f) / (1/(εh - εi) + f/(d εi))`. For
  `d = 3` these are `maxwellGarnett εh εi f` and `maxwellGarnett εi εh (1 - f)`
  (`grid_maxwellGarnett`). The same bounds hold for the trace of the effective matrix divided by `d`
  (`grid_trace_effectiveMatrix`).
* `wiener_bounds`: for a unit vector `E`, the form lies between `reussModulus εh εi f` and
  `voigtModulus εh εi f`.
* `effective_layers_normal`, `effective_layers_tangent`: a laminate attains the lower Wiener bound
  normal to its layers and the upper one along them. So the Hashin-Shtrikman bounds hold for the
  average over the directions and not for each direction (`laminate_example`).

The proofs are written for a finite abelian group `G` with steps `s : ι → G`, and the grid is the
case `gridStep`. They use that the differences commute. The key identity and the Hashin-Shtrikman
upper bound also use that the steps generate the group. The attainment of the minimum, the matrix,
the Hashin-Shtrikman lower bound and the Wiener bounds do not. The difference operator is Mathlib's
`fwdDiff`.

## Scope

This is a finite periodic grid with forward differences. No continuum limit is taken. The
coefficients are real and positive with two phases, so this is not a statement about complex
permittivity and not a certificate for a spectrum. No claim is made that the Hashin-Shtrikman bounds
are attained or optimal on the grid. The results are classical (O. Wiener, 1912; Z. Hashin and
S. Shtrikman, J. Appl. Phys. 33, 3125 (1962); G. W. Milton, The Theory of Composites, Cambridge
University Press, 2002), and no novelty is claimed.
-/

namespace SKEFTHawking.Metamaterial.FinitePeriodicComposite

open Finset
open scoped BigOperators

variable {G ι : Type*} [AddCommGroup G]

/-! ## Forward differences -/

/-- Differences in two directions commute. -/
theorem fwdDiff_comm (s t : G) (φ : G → ℝ) :
    fwdDiff s (fwdDiff t φ) = fwdDiff t (fwdDiff s φ) := by
  ext x
  simp only [fwdDiff, add_right_comm x s t]
  ring

/-- `fwdDiff_const_smul` at a point, for real functions. -/
theorem fwdDiff_const_mul_apply (t : G) (c : ℝ) (φ : G → ℝ) (x : G) :
    fwdDiff t (fun y => c * φ y) x = c * fwdDiff t φ x :=
  congrFun (fwdDiff_const_smul t c φ) x

/-- `fwdDiff_add` at a point, for real functions. -/
theorem fwdDiff_add_apply (t : G) (φ ψ : G → ℝ) (x : G) :
    fwdDiff t (fun y => φ y + ψ y) x = fwdDiff t φ x + fwdDiff t ψ x :=
  congrFun (fwdDiff_add t φ ψ) x

/-- `fwdDiff_finsetSum` at a point, for real functions. -/
theorem fwdDiff_sum_apply {κ : Type*} (u : Finset κ) (t : G) (φ : κ → G → ℝ) (x : G) :
    fwdDiff t (fun y => ∑ k ∈ u, φ k y) x = ∑ k ∈ u, fwdDiff t (φ k) x := by
  simpa only [Finset.sum_apply, Finset.sum_fn] using congrFun (fwdDiff_finsetSum t u φ) x

variable [Fintype G]

/-- The mean over the cell is invariant under shifts. -/
theorem expect_shift (t : G) (g : G → ℝ) : 𝔼 x, g (x + t) = 𝔼 x, g x :=
  Fintype.expect_equiv (Equiv.addRight t) _ _ fun _ => rfl

/-- A difference has mean zero. -/
theorem expect_fwdDiff (t : G) (φ : G → ℝ) : 𝔼 x, fwdDiff t φ x = 0 := by
  simp only [fwdDiff, expect_sub_distrib, expect_shift, sub_self]

/-- Summation by parts. The adjoint of the difference in direction `t` is the difference in
direction `-t`. -/
theorem expect_mul_fwdDiff (t : G) (u v : G → ℝ) :
    𝔼 x, u x * fwdDiff t v x = 𝔼 x, fwdDiff (-t) u x * v x := by
  have h := expect_shift t fun y => u (y - t) * v y
  simp only [add_sub_cancel_right] at h
  simp only [fwdDiff, ← sub_eq_add_neg, mul_sub, sub_mul, expect_sub_distrib, h]

/-- Exchange of two differences under the mean. -/
theorem expect_fwdDiff_mul_fwdDiff (s t : G) (u v : G → ℝ) :
    𝔼 x, fwdDiff s u x * fwdDiff t v x = 𝔼 x, fwdDiff (-t) u x * fwdDiff (-s) v x := by
  rw [expect_mul_fwdDiff, expect_mul_fwdDiff, neg_neg, fwdDiff_comm]

/-- Forward and backward differences have the same mean square. -/
theorem expect_sq_fwdDiff_neg (t : G) (φ : G → ℝ) :
    𝔼 x, fwdDiff (-t) φ x ^ 2 = 𝔼 x, fwdDiff t φ x ^ 2 := by
  simp only [sq]
  rw [expect_fwdDiff_mul_fwdDiff, neg_neg]

variable [Fintype ι]

/-- The mean square of a divergence is at most the total mean square of the differences. This is
where commuting differences are used. -/
theorem expect_sq_divergence_le (s : ι → G) (ψ : ι → G → ℝ) :
    𝔼 x, (∑ a, fwdDiff (s a) (ψ a) x) ^ 2 ≤ ∑ a, ∑ b, 𝔼 x, fwdDiff (s b) (ψ a) x ^ 2 := by
  have h1 : 𝔼 x, (∑ a, fwdDiff (s a) (ψ a) x) ^ 2 =
      ∑ a, ∑ b, 𝔼 x, fwdDiff (-s b) (ψ a) x * fwdDiff (-s a) (ψ b) x := by
    simp only [sq, sum_mul_sum, expect_sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => expect_fwdDiff_mul_fwdDiff _ _ _ _
  have h2 : ∀ a b, 𝔼 x, fwdDiff (-s b) (ψ a) x * fwdDiff (-s a) (ψ b) x ≤
      1 / 2 * 𝔼 x, fwdDiff (s b) (ψ a) x ^ 2 + 1 / 2 * 𝔼 x, fwdDiff (s a) (ψ b) x ^ 2 := by
    intro a b
    rw [← expect_sq_fwdDiff_neg (s b), ← expect_sq_fwdDiff_neg (s a), mul_expect, mul_expect,
      ← expect_add_distrib]
    refine expect_le_expect fun x _ => ?_
    nlinarith [sq_nonneg (fwdDiff (-s b) (ψ a) x - fwdDiff (-s a) (ψ b) x)]
  rw [h1]
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => h2 a b).trans (le_of_eq ?_)
  simp only [sum_add_distrib, ← mul_sum]
  rw [sum_comm (f := fun a b => 𝔼 x, fwdDiff (s a) (ψ b) x ^ 2)]
  ring

omit [Fintype G] [Fintype ι] in
/-- If the shifts generate the group, a function with all differences zero is constant. -/
theorem eq_of_fwdDiff_eq_zero {s : ι → G} (hs : AddSubgroup.closure (Set.range s) = ⊤)
    {g : G → ℝ} (hg : ∀ a x, fwdDiff (s a) g x = 0) (x : G) : g x = g 0 := by
  have key : ∀ y ∈ AddSubgroup.closure (Set.range s), ∀ z, g (z + y) = g z := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      exact fun z => sub_eq_zero.1 (hg a z)
    | zero => simp
    | add y y' _ _ h h' => exact fun z => by rw [← add_assoc, h', h]
    | neg y _ h => exact fun z => by rw [← h (z + -y), neg_add_cancel_right]
  simpa using key x (hs ▸ AddSubgroup.mem_top x) 0

/-- Solvability of the discrete equation `∇* (ε ∇ g) = h`, where `∇*` is the adjoint of `∇`: if the
shifts generate the group and `ε > 0`, there is a solution for every `h` of mean zero. -/
theorem exists_divergence_eq {s : ι → G} (hs : AddSubgroup.closure (Set.range s) = ⊤)
    {ε : G → ℝ} (hε : ∀ x, 0 < ε x) {h : G → ℝ} (hh : 𝔼 x, h x = 0) :
    ∃ g : G → ℝ, ∀ x,
      ∑ a, fwdDiff (-s a) (fun y => ε y * fwdDiff (s a) g y) x = h x := by
  let T : (G → ℝ) →ₗ[ℝ] (G → ℝ) :=
    { toFun := fun g x =>
        ∑ a, fwdDiff (-s a) (fun y => ε y * fwdDiff (s a) g y) x + 𝔼 y, g y
      map_add' := fun g g' => by
        ext x
        simp only [Pi.add_apply, expect_add_distrib]
        rw [add_add_add_comm, ← sum_add_distrib]
        congr 1
        refine sum_congr rfl fun a _ => ?_
        simp only [fwdDiff, Pi.add_apply]
        ring
      map_smul' := fun c g => by
        ext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_expect, mul_add, mul_sum]
        congr 1
        refine sum_congr rfl fun a _ => ?_
        simp only [fwdDiff, Pi.smul_apply, smul_eq_mul]
        ring }
  have hmean : ∀ g, 𝔼 x, T g x = 𝔼 x, g x := fun g => by
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, expect_add_distrib, expect_sum_comm,
      expect_fwdDiff, sum_const_zero, zero_add]
    exact Fintype.expect_const _
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun g hg => ?_
    have hm : 𝔼 x, g x = 0 := by rw [← hmean, hg]; simp
    have h0 : ∀ x, ∑ a, fwdDiff (-s a) (fun y => ε y * fwdDiff (s a) g y) x = 0 := fun x => by
      have := congrFun hg x
      change _ + 𝔼 y, g y = 0 at this
      rwa [hm, add_zero] at this
    have h1 : 𝔼 x, ∑ a, ε x * fwdDiff (s a) g x ^ 2 = 0 := by
      have h2 : 𝔼 x, (∑ a, fwdDiff (-s a) (fun y => ε y * fwdDiff (s a) g y) x) * g x = 0 :=
        expect_eq_zero fun x _ => by rw [h0, zero_mul]
      rw [← h2]
      simp only [sum_mul, expect_sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [← expect_mul_fwdDiff]
      exact expect_congr rfl fun x _ => by ring
    have h3 : ∀ x a, 0 ≤ ε x * fwdDiff (s a) g x ^ 2 := fun x a =>
      mul_nonneg (hε x).le (sq_nonneg _)
    have h4 : ∀ a x, fwdDiff (s a) g x = 0 := fun a x => by
      have h5 := (expect_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun a _ => h3 x a).1 h1 x
        (mem_univ x)
      have h6 := (sum_eq_zero_iff_of_nonneg fun a _ => h3 x a).1 h5 a (mem_univ a)
      simpa [(hε x).ne'] using h6
    have h7 := eq_of_fwdDiff_eq_zero hs h4
    have h8 : g 0 = 0 := by
      rw [← hm, expect_congr rfl fun x _ => h7 x, Fintype.expect_const]
    ext x
    rw [h7 x, h8, Pi.zero_apply]
  obtain ⟨g, hg⟩ := LinearMap.injective_iff_surjective.1 hinj h
  have hm : 𝔼 x, g x = 0 := by rw [← hmean, hg, hh]
  refine ⟨g, fun x => ?_⟩
  have := congrFun hg x
  change _ + 𝔼 y, g y = _ at this
  rwa [hm, add_zero] at this

/-! ## The effective quadratic form -/

/-- The mean energy `⟨ε |E + ∇φ|²⟩` of the potential `φ` in the applied field `E`. -/
noncomputable def energy (s : ι → G) (ε : G → ℝ) (E : ι → ℝ) (φ : G → ℝ) : ℝ :=
  𝔼 x, ε x * ∑ a, (E a + fwdDiff (s a) φ x) ^ 2

/-- The effective quadratic form `E·ε*E`, the infimum of the mean energy over all potentials. It is
attained (`isLeast_effective`) and is a quadratic form (`effective_eq_effectiveMatrix`). -/
noncomputable def effective (s : ι → G) (ε : G → ℝ) (E : ι → ℝ) : ℝ :=
  ⨅ φ : G → ℝ, energy s ε E φ

/-- The energy of a nonnegative coefficient is nonnegative. -/
theorem energy_nonneg (s : ι → G) {ε : G → ℝ} (hε : ∀ x, 0 ≤ ε x) (E : ι → ℝ) (φ : G → ℝ) :
    0 ≤ energy s ε E φ :=
  expect_nonneg fun x _ => mul_nonneg (hε x) (sum_nonneg fun _ _ => sq_nonneg _)

/-- Every potential gives an upper bound on the effective quadratic form. -/
theorem effective_le_energy (s : ι → G) {ε : G → ℝ} (hε : ∀ x, 0 ≤ ε x) (E : ι → ℝ)
    (φ : G → ℝ) : effective s ε E ≤ energy s ε E φ :=
  ciInf_le ⟨0, by rintro _ ⟨φ, rfl⟩; exact energy_nonneg s hε E φ⟩ φ

/-- Existence of a corrector: a potential `φ` with `⟨ε (E + ∇φ)·∇η⟩ = 0` for all `η`. It is obtained
by projecting the field `√ε E` orthogonally onto the fields `√ε ∇φ`. -/
theorem exists_corrector (s : ι → G) {ε : G → ℝ} (hε : ∀ x, 0 ≤ ε x) (E : ι → ℝ) :
    ∃ φ : G → ℝ, ∀ η : G → ℝ,
      𝔼 x, ε x * ∑ a, (E a + fwdDiff (s a) φ x) * fwdDiff (s a) η x = 0 := by
  let D : (G → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (G × ι) :=
    { toFun := fun φ => WithLp.toLp 2 fun p => √(ε p.1) * fwdDiff (s p.2) φ p.1
      map_add' := fun φ ψ => by
        ext p
        simp only [fwdDiff_add, Pi.add_apply, PiLp.add_apply, mul_add]
      map_smul' := fun c φ => by
        ext p
        simp only [fwdDiff_const_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
  obtain ⟨_, ⟨φ, rfl⟩, z, hz, hE⟩ := (LinearMap.range D).exists_add_mem_mem_orthogonal
    (WithLp.toLp 2 fun p => √(ε p.1) * E p.2)
  refine ⟨fun y => -φ y, fun η => ?_⟩
  have h1 : ∀ x a, z (x, a) = √(ε x) * (E a + fwdDiff (s a) (fun y => -φ y) x) := fun x a => by
    have h := congrArg (fun v : EuclideanSpace ℝ (G × ι) => v (x, a)) hE
    simp only [D, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply] at h
    simp only [fwdDiff] at h ⊢
    linarith
  have h2 : ∑ x, ε x * ∑ a, (E a + fwdDiff (s a) (fun y => -φ y) x) * fwdDiff (s a) η x = 0 := by
    have h := Submodule.mem_orthogonal _ _ |>.1 hz (D η) (LinearMap.mem_range_self D η)
    rw [PiLp.inner_apply, Fintype.sum_prod_type] at h
    rw [← h]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [h1]
    simp only [D, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial]
    linear_combination (-(E a + fwdDiff (s a) (fun y => -φ y) x) * fwdDiff (s a) η x) *
      Real.mul_self_sqrt (hε x)
  rw [Fintype.expect_eq_sum_div_card, h2, zero_div]

/-- A corrector minimizes the energy. -/
theorem isLeast_energy_of_corrector {s : ι → G} {ε : G → ℝ} (hε : ∀ x, 0 ≤ ε x) {E : ι → ℝ}
    {φ : G → ℝ} (hφ : ∀ η : G → ℝ,
      𝔼 x, ε x * ∑ a, (E a + fwdDiff (s a) φ x) * fwdDiff (s a) η x = 0) :
    IsLeast (Set.range (energy s ε E)) (energy s ε E φ) := by
  refine ⟨⟨φ, rfl⟩, ?_⟩
  rintro _ ⟨ψ, rfl⟩
  have h : energy s ε E ψ = energy s ε E φ +
      2 * (𝔼 x, ε x * ∑ a, (E a + fwdDiff (s a) φ x) * fwdDiff (s a) (fun y => ψ y - φ y) x) +
      𝔼 x, ε x * ∑ a, fwdDiff (s a) (fun y => ψ y - φ y) x ^ 2 := by
    rw [energy, energy, mul_expect, ← expect_add_distrib, ← expect_add_distrib]
    refine expect_congr rfl fun x _ => ?_
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [fwdDiff]
    ring
  rw [h, hφ, mul_zero, add_zero]
  exact le_add_of_nonneg_right
    (expect_nonneg fun x _ => mul_nonneg (hε x) (sum_nonneg fun _ _ => sq_nonneg _))

/-- The energy of a corrector is the effective quadratic form. -/
theorem effective_eq_of_corrector {s : ι → G} {ε : G → ℝ} (hε : ∀ x, 0 ≤ ε x) {E : ι → ℝ}
    {φ : G → ℝ} (hφ : ∀ η : G → ℝ,
      𝔼 x, ε x * ∑ a, (E a + fwdDiff (s a) φ x) * fwdDiff (s a) η x = 0) :
    effective s ε E = energy s ε E φ :=
  (isLeast_energy_of_corrector hε hφ).csInf_eq

/-- **The infimum is a minimum**, for every nonnegative coefficient. The shifts need not generate
the group. -/
theorem isLeast_effective (s : ι → G) {ε : G → ℝ} (hε : ∀ x, 0 ≤ ε x) (E : ι → ℝ) :
    IsLeast (Set.range (energy s ε E)) (effective s ε E) := by
  obtain ⟨φ, hφ⟩ := exists_corrector s hε E
  rw [effective_eq_of_corrector hε hφ]
  exact isLeast_energy_of_corrector hε hφ

/-- The Gram matrix of the correctors of the unit fields represents the effective quadratic form.
The matrix itself is given explicitly by `effectiveMatrix`. -/
private theorem exists_symm_matrix [DecidableEq ι] (s : ι → G) {ε : G → ℝ} (hε : ∀ x, 0 ≤ ε x) :
    ∃ A : Matrix ι ι ℝ, A.IsSymm ∧ ∀ E, effective s ε E = E ⬝ᵥ A.mulVec E := by
  choose φ hφ using fun a : ι => exists_corrector s hε (Pi.single a 1)
  let v : ι → ι → G → ℝ := fun a c x => (Pi.single a 1 : ι → ℝ) c + fwdDiff (s c) (φ a) x
  let A : Matrix ι ι ℝ := Matrix.of fun a b => 𝔼 x, ε x * ∑ c, v a c x * v b c x
  have hv : ∀ (E : ι → ℝ) c x,
      E c + fwdDiff (s c) (fun y => ∑ a, E a * φ a y) x = ∑ a, E a * v a c x := by
    intro E c x
    simp only [v, mul_add, sum_add_distrib, fwdDiff_sum_apply, fwdDiff_const_mul_apply]
    congr 1
    simp [Pi.single_apply]
  have hA : ∀ E, effective s ε E = E ⬝ᵥ A.mulVec E := by
    intro E
    rw [effective_eq_of_corrector hε (φ := fun y => ∑ a, E a * φ a y)]
    · simp only [energy, hv, dotProduct, Matrix.mulVec, A, Matrix.of_apply, mul_sum, sq,
        expect_sum_comm, mul_expect, expect_mul, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => expect_congr rfl fun x _ => ?_
      ring
    · intro η
      have h : ∀ x, ε x * ∑ c, (∑ a, E a * v a c x) * fwdDiff (s c) η x =
          ∑ a, E a * (ε x * ∑ c, v a c x * fwdDiff (s c) η x) := fun x => by
        simp only [sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
      simp only [hv, h, expect_sum_comm, ← mul_expect]
      exact sum_eq_zero fun a _ => by rw [hφ a η, mul_zero]
  refine ⟨A, ?_, hA⟩
  ext a b
  simp only [Matrix.transpose_apply, A, Matrix.of_apply, mul_comm (v b _ _)]

/-- **The effective matrix**, defined from the effective quadratic form `Q` by polarization:
the entry `(a, b)` is `(Q (e_a + e_b) - Q e_a - Q e_b) / 2`. That it represents `Q` is
`effective_eq_effectiveMatrix`. -/
noncomputable def effectiveMatrix [DecidableEq ι] (s : ι → G) (ε : G → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b => (effective s ε (Pi.single a 1 + Pi.single b 1) -
    effective s ε (Pi.single a 1) - effective s ε (Pi.single b 1)) / 2

/-- The effective matrix is symmetric. -/
theorem effectiveMatrix_isSymm [DecidableEq ι] (s : ι → G) (ε : G → ℝ) :
    (effectiveMatrix s ε).IsSymm := by
  ext a b
  simp only [effectiveMatrix, Matrix.transpose_apply, Matrix.of_apply]
  rw [add_comm (Pi.single b 1 : ι → ℝ)]
  ring

/-- A symmetric matrix that represents the effective quadratic form is the effective matrix. -/
theorem eq_effectiveMatrix [DecidableEq ι] {s : ι → G} {ε : G → ℝ} {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (h : ∀ E, effective s ε E = E ⬝ᵥ A.mulVec E) : A = effectiveMatrix s ε := by
  ext a b
  have hab : A b a = A a b := hA.apply a b
  simp only [effectiveMatrix, Matrix.of_apply, h, Matrix.mulVec_add, add_dotProduct,
    dotProduct_add, Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply, hab]
  ring

/-- **The effective tensor.** The effective quadratic form is that of the effective matrix, for
every nonnegative coefficient. The content is that the infimum over the potentials is a quadratic
form in the applied field. -/
theorem effective_eq_effectiveMatrix [DecidableEq ι] (s : ι → G) {ε : G → ℝ} (hε : ∀ x, 0 ≤ ε x)
    (E : ι → ℝ) : effective s ε E = E ⬝ᵥ (effectiveMatrix s ε).mulVec E := by
  obtain ⟨A, hA, h⟩ := exists_symm_matrix s hε
  rw [← eq_effectiveMatrix hA h, h]

/-- The trace of the effective matrix is the sum of the effective quadratic form over the
coordinate directions. -/
theorem trace_effectiveMatrix [DecidableEq ι] (s : ι → G) {ε : G → ℝ} (hε : ∀ x, 0 ≤ ε x) :
    (effectiveMatrix s ε).trace = ∑ a, effective s ε (Pi.single a 1) := by
  refine sum_congr rfl fun a _ => ?_
  rw [effective_eq_effectiveMatrix s hε]
  simp

/-- The effective quadratic form of a nonnegative coefficient is nonnegative. -/
theorem effective_nonneg (s : ι → G) {ε : G → ℝ} (hε : ∀ x, 0 ≤ ε x) (E : ι → ℝ) :
    0 ≤ effective s ε E :=
  le_ciInf fun φ => energy_nonneg s hε E φ

/-- The effective quadratic form of a positive coefficient is positive for a nonzero applied field.
A field of zero energy would be minus a gradient, and a gradient has mean zero. The shifts need not
generate the group. -/
theorem effective_pos (s : ι → G) {ε : G → ℝ} (hε : ∀ x, 0 < ε x) {E : ι → ℝ} (hE : E ≠ 0) :
    0 < effective s ε E := by
  have hε' : ∀ x, 0 ≤ ε x := fun x => (hε x).le
  refine (effective_nonneg s hε' E).lt_of_ne fun h => hE ?_
  obtain ⟨φ, hφ⟩ := (isLeast_effective s hε' E).1
  have h0 : 𝔼 x, ε x * ∑ a, (E a + fwdDiff (s a) φ x) ^ 2 = 0 := hφ.trans h.symm
  have hx := (expect_eq_zero_iff_of_nonneg fun x _ =>
    mul_nonneg (hε' x) (sum_nonneg fun _ _ => sq_nonneg _)).1 h0
  have hz : ∀ a x, E a + fwdDiff (s a) φ x = 0 := fun a x => by
    have h1 := (mul_eq_zero.1 (hx x (mem_univ x))).resolve_left (hε x).ne'
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h1 a (mem_univ a))
  ext a
  have hm : 𝔼 x, (E a + fwdDiff (s a) φ x) = E a := by
    rw [expect_add_distrib, expect_fwdDiff, add_zero, Fintype.expect_const]
  rw [← hm, Pi.zero_apply]
  exact expect_eq_zero fun x _ => hz a x

/-- **The effective matrix is positive semidefinite** for every nonnegative coefficient. -/
theorem effectiveMatrix_posSemidef [DecidableEq ι] (s : ι → G) {ε : G → ℝ} (hε : ∀ x, 0 ≤ ε x) :
    (effectiveMatrix s ε).PosSemidef :=
  .of_dotProduct_mulVec_nonneg (effectiveMatrix_isSymm s ε) fun E => by
    rw [star_trivial, ← effective_eq_effectiveMatrix s hε]
    exact effective_nonneg s hε E

/-- **The effective matrix is positive definite** for every positive coefficient. The shifts need
not generate the group. -/
theorem effectiveMatrix_posDef [DecidableEq ι] (s : ι → G) {ε : G → ℝ} (hε : ∀ x, 0 < ε x) :
    (effectiveMatrix s ε).PosDef :=
  .of_dotProduct_mulVec_pos (effectiveMatrix_isSymm s ε) fun E hE => by
    rw [star_trivial, ← effective_eq_effectiveMatrix s fun x => (hε x).le]
    exact effective_pos s hε hE

/-! ## Two phases -/

variable [DecidableEq G]

/-- The indicator `χ` of the inclusion phase `S`. -/
def phase (S : Finset G) (x : G) : ℝ := if x ∈ S then 1 else 0

/-- The volume fraction of the phase `S`. -/
noncomputable def volumeFraction (S : Finset G) : ℝ := (S.card : ℝ) / Fintype.card G

/-- The two-phase coefficient, equal to `εi` on `S` and to `εh` elsewhere. -/
def twoPhase (εh εi : ℝ) (S : Finset G) (x : G) : ℝ := if x ∈ S then εi else εh

omit [AddCommGroup G] [Fintype G] in
/-- The coefficient in terms of the indicator of the inclusion phase. -/
theorem twoPhase_eq (εh εi : ℝ) (S : Finset G) :
    twoPhase εh εi S = fun x => εh + (εi - εh) * phase S x := by
  ext x
  by_cases h : x ∈ S <;> simp [twoPhase, phase, h]

omit [AddCommGroup G] in
/-- Exchanging the names of the phases does not change the coefficient. -/
theorem twoPhase_compl (εh εi : ℝ) (S : Finset G) : twoPhase εi εh Sᶜ = twoPhase εh εi S := by
  ext x
  by_cases h : x ∈ S <;> simp [twoPhase, h]

omit [AddCommGroup G] [Fintype G] in
/-- The coefficient of two positive phases is positive. -/
theorem twoPhase_pos {εh εi : ℝ} (hh : 0 < εh) (hi : 0 < εi) (S : Finset G) (x : G) :
    0 < twoPhase εh εi S x := by
  unfold twoPhase; split_ifs <;> assumption

omit [AddCommGroup G] in
/-- The mean of the indicator is the volume fraction. -/
theorem expect_phase (S : Finset G) : 𝔼 x, phase S x = volumeFraction S := by
  rw [Fintype.expect_eq_sum_div_card]
  simp [phase, volumeFraction]

omit [AddCommGroup G] [DecidableEq G] in
/-- Volume fractions are nonnegative. -/
theorem volumeFraction_nonneg (S : Finset G) : 0 ≤ volumeFraction S := by
  unfold volumeFraction; positivity

omit [AddCommGroup G] [DecidableEq G] in
/-- Volume fractions are at most one. -/
theorem volumeFraction_le_one (S : Finset G) : volumeFraction S ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast S.card_le_univ) (by positivity)

/-- The volume fractions of the two phases add up to one. -/
theorem volumeFraction_compl (S : Finset G) : volumeFraction Sᶜ = 1 - volumeFraction S := by
  rw [← expect_phase, ← expect_phase, eq_sub_iff_add_eq, ← expect_add_distrib,
    ← Fintype.expect_const (ι := G) (1 : ℝ)]
  refine expect_congr rfl fun x _ => ?_
  by_cases h : x ∈ S <;> simp [phase, h]

/-- The variance of the indicator is `f (1 - f)`. -/
theorem expect_sq_phase_sub (S : Finset G) :
    𝔼 x, (phase S x - volumeFraction S) ^ 2 = volumeFraction S * (1 - volumeFraction S) := by
  have h : ∀ x, (phase S x - volumeFraction S) ^ 2 =
      (1 - 2 * volumeFraction S) * phase S x + volumeFraction S ^ 2 := fun x => by
    by_cases h : x ∈ S <;> simp only [phase, h, ite_true, ite_false] <;> ring
  simp only [h, expect_add_distrib, ← mul_expect, expect_phase, Fintype.expect_const]
  ring

/-! ## The key identity -/

/-- The inequality in the key identity, with weights `p` and `q`. -/
theorem sum_dual_le (s : ι → G) (S : Finset G) (ψ : ι → G → ℝ) (p : ℝ) {q : ℝ} (hq : 0 < q) :
    ∑ a, (2 * p * (𝔼 x, phase S x * fwdDiff (s a) (ψ a) x) -
      q * ∑ b, 𝔼 x, fwdDiff (s b) (ψ a) x ^ 2) ≤
      p ^ 2 / q * (volumeFraction S * (1 - volumeFraction S)) := by
  set f := volumeFraction S
  have hv : 𝔼 x, (phase S x - f) ^ 2 = f * (1 - f) := expect_sq_phase_sub S
  let w : G → ℝ := fun x => ∑ a, fwdDiff (s a) (ψ a) x
  have hw : 𝔼 x, w x = 0 := by simp only [w, expect_sum_comm, expect_fwdDiff, sum_const_zero]
  have h1 : ∑ a, 𝔼 x, phase S x * fwdDiff (s a) (ψ a) x = 𝔼 x, phase S x * w x := by
    simp only [w, mul_sum, expect_sum_comm]
  have h2 : 0 ≤ p ^ 2 * (f * (1 - f)) - 2 * p * q * (𝔼 x, phase S x * w x) +
      q ^ 2 * 𝔼 x, w x ^ 2 := by
    have h3 : 0 ≤ 𝔼 x, (p * (phase S x - f) - q * w x) ^ 2 := expect_nonneg fun x _ => sq_nonneg _
    have h4 : ∀ x, (p * (phase S x - f) - q * w x) ^ 2 = p ^ 2 * (phase S x - f) ^ 2 +
        -(2 * p * q) * (phase S x * w x) + 2 * p * q * f * w x + q ^ 2 * w x ^ 2 :=
      fun x => by ring
    simp only [h4, expect_add_distrib, ← mul_expect, hv, hw] at h3
    linarith
  have h5 := expect_sq_divergence_le s ψ
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, h1, div_mul_eq_mul_div, le_div_iff₀ hq]
  nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg q)]

/-- Potentials for which the key identity is attained. -/
theorem exists_dual_eq {s : ι → G} (hs : AddSubgroup.closure (Set.range s) = ⊤) (S : Finset G) :
    ∃ ψ : ι → G → ℝ,
      ∑ a, 𝔼 x, phase S x * fwdDiff (s a) (ψ a) x =
        volumeFraction S * (1 - volumeFraction S) ∧
      ∑ a, ∑ b, 𝔼 x, fwdDiff (s b) (ψ a) x ^ 2 =
        volumeFraction S * (1 - volumeFraction S) := by
  obtain ⟨g, hg⟩ := exists_divergence_eq hs (ε := fun _ => 1) (fun _ => one_pos)
    (h := fun x => phase S x - volumeFraction S) (by
      rw [expect_sub_distrib, expect_phase, Fintype.expect_const, sub_self])
  simp only [one_mul] at hg
  have hg' : ∀ x, ∑ a, fwdDiff (s a) (fwdDiff (-s a) g) x = phase S x - volumeFraction S :=
    fun x => by rw [← hg x]; exact sum_congr rfl fun a _ => by rw [fwdDiff_comm]
  have hv := expect_sq_phase_sub S
  refine ⟨fun a => fwdDiff (-s a) g, ?_, ?_⟩
  · rw [← expect_sum_comm, ← hv]
    simp only [← mul_sum, hg']
    have h : ∀ x, phase S x * (phase S x - volumeFraction S) =
        (phase S x - volumeFraction S) ^ 2 +
          volumeFraction S * (phase S x - volumeFraction S) := fun x => by ring
    simp only [h, expect_add_distrib, ← mul_expect, expect_sub_distrib, expect_phase,
      Fintype.expect_const, sub_self, mul_zero, add_zero]
  · rw [← hv]
    have h : ∀ a b, 𝔼 x, fwdDiff (s b) (fwdDiff (-s a) g) x ^ 2 =
        𝔼 x, fwdDiff (-s b) (fwdDiff (s b) g) x * fwdDiff (s a) (fwdDiff (-s a) g) x := by
      intro a b
      simp only [sq]
      conv_lhs => enter [2, x, 1]; rw [fwdDiff_comm]
      rw [expect_fwdDiff_mul_fwdDiff, neg_neg]
    simp only [h, ← expect_sum_comm, ← sum_mul, ← mul_sum, hg']
    exact expect_congr rfl fun x _ => by rw [sq, ← hg x]

/-- **Key identity, in dual form.** For every phase arrangement `S`, the maximum of
`Σ_a (2⟨χ ∂_a ψ_a⟩ - ⟨|∇ψ_a|²⟩)` over families of potentials `ψ_a` is `f (1 - f)`. The sum is
separable, so this is the sum over the directions of the separate maxima. The maximum for the
direction `a` is the mean square of the orthogonal projection of the field `χ e_a` onto the
gradients (this standard fact is not used and not formalized here). -/
theorem isGreatest_dual {s : ι → G} (hs : AddSubgroup.closure (Set.range s) = ⊤) (S : Finset G) :
    IsGreatest (Set.range fun ψ : ι → G → ℝ =>
      ∑ a, (2 * (𝔼 x, phase S x * fwdDiff (s a) (ψ a) x) -
        ∑ b, 𝔼 x, fwdDiff (s b) (ψ a) x ^ 2))
      (volumeFraction S * (1 - volumeFraction S)) := by
  constructor
  · obtain ⟨ψ, h1, h2⟩ := exists_dual_eq hs S
    refine ⟨ψ, ?_⟩
    simp only [sum_sub_distrib, ← mul_sum, h1, h2]
    ring
  · rintro _ ⟨ψ, rfl⟩
    simpa using sum_dual_le s S ψ 1 one_pos

/-! ## Hashin-Shtrikman bounds -/

/-- The Hashin-Shtrikman expression in dimension `d` with reference phase `ε₀`, other phase `ε₁` and
volume fraction `f` of the other phase. It is used only for `ε₁ ≠ ε₀`. -/
noncomputable def hashinShtrikman (d : ℕ) (ε₀ ε₁ f : ℝ) : ℝ :=
  ε₀ + f / (1 / (ε₁ - ε₀) + (1 - f) / (d * ε₀))

/-- In dimension three the expression is the Maxwell-Garnett formula with host `ε₀` and inclusion
`ε₁`. -/
theorem hashinShtrikman_three {ε₀ ε₁ f : ℝ} (h0 : 0 < ε₀) (h1 : 0 < ε₁) (hne : ε₁ ≠ ε₀)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) : hashinShtrikman 3 ε₀ ε₁ f = maxwellGarnett ε₀ ε₁ f := by
  have hD : 0 < ε₁ + 2 * ε₀ - f * (ε₁ - ε₀) := by
    nlinarith [mul_nonneg hf0 h0.le, mul_nonneg (sub_nonneg.2 hf1) h1.le]
  have hδ : ε₁ - ε₀ ≠ 0 := sub_ne_zero.2 hne
  have h : 1 / (ε₁ - ε₀) + (1 - f) / (((3 : ℕ) : ℝ) * ε₀) =
      (ε₁ + 2 * ε₀ - f * (ε₁ - ε₀)) / ((ε₁ - ε₀) * (3 * ε₀)) := by
    push_cast
    field_simp
    ring
  rw [hashinShtrikman, h, maxwellGarnett, div_div_eq_mul_div, eq_div_iff hD.ne', add_mul,
    div_mul_cancel₀ _ hD.ne']
  ring

omit [DecidableEq G] in
/-- Expansion of the energy of a coefficient `ε₀ + δ χ` around the field `r E` in the phase. -/
theorem energy_affine (s : ι → G) (ε₀ δ r : ℝ) (χ : G → ℝ) (E : ι → ℝ) (φ : G → ℝ) :
    energy s (fun x => ε₀ + δ * χ x) E φ =
      ε₀ * (∑ a, E a ^ 2 + ∑ a, 𝔼 x, fwdDiff (s a) φ x ^ 2) +
        δ * (2 * r - r ^ 2) * (∑ a, E a ^ 2) * (𝔼 x, χ x) +
        2 * δ * r * (𝔼 x, χ x * ∑ a, E a * fwdDiff (s a) φ x) +
        δ * 𝔼 x, χ x * ∑ a, ((1 - r) * E a + fwdDiff (s a) φ x) ^ 2 := by
  have h0 : 𝔼 x, ∑ a, E a * fwdDiff (s a) φ x = 0 := by
    simp only [expect_sum_comm, ← mul_expect, expect_fwdDiff, mul_zero, sum_const_zero]
  have hsq : ∀ (p : ℝ) x, ∑ a, (p * E a + fwdDiff (s a) φ x) ^ 2 =
      p ^ 2 * ∑ a, E a ^ 2 + 2 * p * ∑ a, E a * fwdDiff (s a) φ x +
        ∑ a, fwdDiff (s a) φ x ^ 2 := fun p x => by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  have h1 : ∀ x, (ε₀ + δ * χ x) * ∑ a, (E a + fwdDiff (s a) φ x) ^ 2 =
      ε₀ * ∑ a, E a ^ 2 + 2 * ε₀ * ∑ a, E a * fwdDiff (s a) φ x +
        ε₀ * ∑ a, fwdDiff (s a) φ x ^ 2 + δ * (2 * r - r ^ 2) * (∑ a, E a ^ 2) * χ x +
        2 * δ * r * (χ x * ∑ a, E a * fwdDiff (s a) φ x) +
        δ * (χ x * ∑ a, ((1 - r) * E a + fwdDiff (s a) φ x) ^ 2) := fun x => by
    have h2 := hsq 1 x
    simp only [one_mul] at h2
    rw [h2, hsq]
    ring
  simp only [energy, h1, expect_add_distrib, ← mul_expect, h0, Fintype.expect_const]
  rw [expect_sum_comm]
  ring

/-- Rewrites `d` times the Hashin-Shtrikman expression as the bound with parameter `r`, at the
optimal value of `r`. This is the form in which the bounds are proved below. -/
theorem hashinShtrikman_eq {d : ℕ} {ε₀ ε₁ f r : ℝ} (hd : 0 < d) (h0 : 0 < ε₀) (hne : ε₁ ≠ ε₀)
    (hD : 0 < d * ε₀ + (1 - f) * (ε₁ - ε₀))
    (hr : r = d * ε₀ / (d * ε₀ + (1 - f) * (ε₁ - ε₀))) :
    d * hashinShtrikman d ε₀ ε₁ f =
      d * ε₀ + d * ((ε₁ - ε₀) * (2 * r - r ^ 2) * f) -
        ((ε₁ - ε₀) * r) ^ 2 / ε₀ * (f * (1 - f)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hδ : ε₁ - ε₀ ≠ 0 := sub_ne_zero.2 hne
  have h : 1 / (ε₁ - ε₀) + (1 - f) / (d * ε₀) =
      (d * ε₀ + (1 - f) * (ε₁ - ε₀)) / ((ε₁ - ε₀) * (d * ε₀)) := by
    field_simp
  rw [hashinShtrikman, h, hr]
  generalize hδ' : ε₁ - ε₀ = δ at *
  generalize hD' : d * ε₀ + (1 - f) * δ = D at *
  have hf : (1 - f) * δ = D - d * ε₀ := by linarith
  have h2 : (δ * (d * ε₀ / D)) ^ 2 / ε₀ * (f * (1 - f)) =
      δ * f * (d ^ 2 * ε₀ / D ^ 2) * ((1 - f) * δ) := by
    field_simp
  rw [h2, hf]
  field_simp
  ring

variable [DecidableEq ι]

/-- **Hashin-Shtrikman lower bound, for trial potentials.** The sum over the coordinate directions
of the energies of arbitrary potentials is bounded below. The shifts need not generate the
group. -/
theorem card_mul_hashinShtrikman_le [Nonempty ι] (s : ι → G) {εh εi : ℝ} (hh : 0 < εh)
    (hi : εh < εi) (S : Finset G) (φ : ι → G → ℝ) :
    Fintype.card ι * hashinShtrikman (Fintype.card ι) εh εi (volumeFraction S) ≤
      ∑ a, energy s (twoPhase εh εi S) (Pi.single a 1) (φ a) := by
  have hf1 := volumeFraction_le_one S
  have hδ : 0 < εi - εh := sub_pos.2 hi
  have hd : 0 < Fintype.card ι := Fintype.card_pos
  have hD : 0 < Fintype.card ι * εh + (1 - volumeFraction S) * (εi - εh) :=
    add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (sub_nonneg.2 hf1) hδ.le)
  rw [hashinShtrikman_eq hd hh hi.ne' hD rfl]
  set r := Fintype.card ι * εh / (Fintype.card ι * εh + (1 - volumeFraction S) * (εi - εh))
  have h1 := sum_dual_le s S φ (-((εi - εh) * r)) hh
  rw [neg_sq] at h1
  have h2 : ∀ a, εh + (εi - εh) * (2 * r - r ^ 2) * volumeFraction S -
      (2 * -((εi - εh) * r) * (𝔼 x, phase S x * fwdDiff (s a) (φ a) x) -
        εh * ∑ b, 𝔼 x, fwdDiff (s b) (φ a) x ^ 2) ≤
      energy s (twoPhase εh εi S) (Pi.single a 1) (φ a) := fun a => by
    rw [twoPhase_eq, energy_affine s εh (εi - εh) r, expect_phase]
    have h3 : 0 ≤ (εi - εh) * 𝔼 x, phase S x *
        ∑ b, ((1 - r) * (Pi.single a 1 : ι → ℝ) b + fwdDiff (s b) (φ a) x) ^ 2 :=
      mul_nonneg hδ.le (expect_nonneg fun x _ => mul_nonneg
        (by unfold phase; split_ifs <;> norm_num) (sum_nonneg fun _ _ => sq_nonneg _))
    have h4 : ∑ b, (Pi.single a 1 : ι → ℝ) b ^ 2 = 1 := by simp [Pi.single_apply]
    have h5 : ∀ x, ∑ b, (Pi.single a 1 : ι → ℝ) b * fwdDiff (s b) (φ a) x =
        fwdDiff (s a) (φ a) x := fun x => by simp [Pi.single_apply]
    simp only [h4, h5]
    linarith
  refine le_trans ?_ (sum_le_sum fun a _ => h2 a)
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  linarith

/-- **Hashin-Shtrikman upper bound, for trial potentials.** If the shifts generate the group, there
are potentials for which the sum over the coordinate directions of the energies is bounded above by
the expression with the roles of the phases exchanged. -/
theorem exists_sum_energy_le [Nonempty ι] {s : ι → G}
    (hs : AddSubgroup.closure (Set.range s) = ⊤) {εh εi : ℝ} (hh : 0 < εh) (hi : εh < εi)
    (S : Finset G) :
    ∃ φ : ι → G → ℝ, ∑ a, energy s (twoPhase εh εi S) (Pi.single a 1) (φ a) ≤
      Fintype.card ι * hashinShtrikman (Fintype.card ι) εi εh (1 - volumeFraction S) := by
  have hf0 := volumeFraction_nonneg Sᶜ
  have hf1 := volumeFraction_le_one Sᶜ
  have hi0 : 0 < εi := hh.trans hi
  have hδ : εh - εi < 0 := sub_neg.2 hi
  have hd : 0 < Fintype.card ι := Fintype.card_pos
  have hd' : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
  rw [← volumeFraction_compl, ← twoPhase_compl]
  have hD : 0 < Fintype.card ι * εi + (1 - volumeFraction Sᶜ) * (εh - εi) := by
    nlinarith [mul_le_mul_of_nonneg_right hd' hi0.le, mul_nonneg hf0 (neg_nonneg.2 hδ.le)]
  rw [hashinShtrikman_eq hd hi0 hi.ne hD rfl]
  set r := Fintype.card ι * εi / (Fintype.card ι * εi + (1 - volumeFraction Sᶜ) * (εh - εi))
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_dual_eq hs Sᶜ
  set c := -((εh - εi) * r) / εi with hc
  refine ⟨fun a y => c * ψ a y, ?_⟩
  have h2 : ∀ a, energy s (twoPhase εi εh Sᶜ) (Pi.single a 1) (fun y => c * ψ a y) ≤
      εi + (εh - εi) * (2 * r - r ^ 2) * volumeFraction Sᶜ +
        (2 * ((εh - εi) * r) * c * (𝔼 x, phase Sᶜ x * fwdDiff (s a) (ψ a) x) +
          εi * c ^ 2 * ∑ b, 𝔼 x, fwdDiff (s b) (ψ a) x ^ 2) := fun a => by
    rw [twoPhase_eq, energy_affine s εi (εh - εi) r, expect_phase]
    have h3 : (εh - εi) * 𝔼 x, phase Sᶜ x * ∑ b, ((1 - r) * (Pi.single a 1 : ι → ℝ) b +
        fwdDiff (s b) (fun y => c * ψ a y) x) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hδ.le (expect_nonneg fun x _ => mul_nonneg
        (by unfold phase; split_ifs <;> norm_num) (sum_nonneg fun _ _ => sq_nonneg _))
    have h4 : ∑ b, (Pi.single a 1 : ι → ℝ) b ^ 2 = 1 := by simp [Pi.single_apply]
    have h5 : ∀ x, phase Sᶜ x * ∑ b, (Pi.single a 1 : ι → ℝ) b *
        fwdDiff (s b) (fun y => c * ψ a y) x =
        c * (phase Sᶜ x * fwdDiff (s a) (ψ a) x) := fun x => by
      simp only [fwdDiff_const_mul_apply, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
        mem_univ, ite_true]
      ring
    have h6 : ∑ b, 𝔼 x, fwdDiff (s b) (fun y => c * ψ a y) x ^ 2 =
        c ^ 2 * ∑ b, 𝔼 x, fwdDiff (s b) (ψ a) x ^ 2 := by
      simp only [fwdDiff_const_mul_apply, mul_pow, ← mul_expect, ← mul_sum]
    simp only [h4, h5, h6, ← mul_expect]
    linarith
  refine (sum_le_sum fun a _ => h2 a).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum,
    hψ1, hψ2, hc]
  field_simp
  ring

/-- **Hashin-Shtrikman lower bound.** The average over the coordinate directions of the effective
quadratic form is at least `εh + f / (1 / (εi - εh) + (1 - f) / (d εh))`. The shifts need not
generate the group. -/
theorem hashinShtrikman_le_average [Nonempty ι] (s : ι → G) {εh εi : ℝ} (hh : 0 < εh)
    (hi : εh < εi) (S : Finset G) :
    hashinShtrikman (Fintype.card ι) εh εi (volumeFraction S) ≤
      (∑ a, effective s (twoPhase εh εi S) (Pi.single a 1)) / Fintype.card ι := by
  choose φ hφ using fun a : ι =>
    (isLeast_effective s (fun x => (twoPhase_pos hh (hh.trans hi) S x).le) (Pi.single a 1)).1
  rw [le_div_iff₀' (by exact_mod_cast Fintype.card_pos)]
  simpa only [hφ] using card_mul_hashinShtrikman_le s hh hi S φ

/-- **Hashin-Shtrikman upper bound.** The average over the coordinate directions of the effective
quadratic form is at most the expression with the roles of the phases exchanged. Here the shifts
generate the group. -/
theorem average_le_hashinShtrikman [Nonempty ι] {s : ι → G}
    (hs : AddSubgroup.closure (Set.range s) = ⊤) {εh εi : ℝ} (hh : 0 < εh) (hi : εh < εi)
    (S : Finset G) :
    (∑ a, effective s (twoPhase εh εi S) (Pi.single a 1)) / Fintype.card ι ≤
      hashinShtrikman (Fintype.card ι) εi εh (1 - volumeFraction S) := by
  obtain ⟨φ, hφ⟩ := exists_sum_energy_le hs hh hi S
  rw [div_le_iff₀' (by exact_mod_cast Fintype.card_pos)]
  exact (sum_le_sum fun a _ => effective_le_energy s
    (fun x => (twoPhase_pos hh (hh.trans hi) S x).le) _ _).trans hφ

/-! ## Wiener bounds -/

omit [AddCommGroup G] [DecidableEq ι] [Fintype ι] in
/-- The mean of the coefficient is the arithmetic mean of the phases. -/
theorem expect_twoPhase [Nonempty G] (εh εi : ℝ) (S : Finset G) :
    𝔼 x, twoPhase εh εi S x = voigtModulus εh εi (volumeFraction S) := by
  simp only [twoPhase_eq, expect_add_distrib, ← mul_expect, expect_phase, Fintype.expect_const,
    voigtModulus]
  ring

omit [AddCommGroup G] [DecidableEq ι] [Fintype ι] in
/-- The mean of the inverse coefficient is the inverse of the harmonic mean of the phases. -/
theorem reussModulus_mul_expect_inv [Nonempty G] {εh εi : ℝ} (hh : 0 < εh) (hi : 0 < εi)
    (S : Finset G) :
    reussModulus εh εi (volumeFraction S) * 𝔼 x, (twoPhase εh εi S x)⁻¹ = 1 := by
  have h : ∀ x, (twoPhase εh εi S x)⁻¹ = εh⁻¹ + (εi⁻¹ - εh⁻¹) * phase S x := fun x => by
    by_cases h : x ∈ S <;> simp [twoPhase, phase, h]
  have hD := reuss_denom_pos εh εi _ hh hi (volumeFraction_nonneg S) (volumeFraction_le_one S)
  simp only [h, expect_add_distrib, ← mul_expect, expect_phase, Fintype.expect_const, reussModulus]
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq hD.ne']
  field_simp
  ring

omit [DecidableEq ι] in
/-- **Wiener bounds.** For a unit applied field the effective quadratic form lies between the
harmonic mean and the arithmetic mean of the phases. The shifts need not generate the group. -/
theorem wiener_bounds (s : ι → G) {εh εi : ℝ} (hh : 0 < εh) (hi : 0 < εi) (S : Finset G)
    {E : ι → ℝ} (hE : ∑ a, E a ^ 2 = 1) :
    reussModulus εh εi (volumeFraction S) ≤ effective s (twoPhase εh εi S) E ∧
      effective s (twoPhase εh εi S) E ≤ voigtModulus εh εi (volumeFraction S) := by
  have hε := twoPhase_pos hh hi S
  constructor
  · refine le_ciInf fun φ => ?_
    set R := reussModulus εh εi (volumeFraction S)
    have hR : R * 𝔼 x, (twoPhase εh εi S x)⁻¹ = 1 := reussModulus_mul_expect_inv hh hi S
    have h1 : 𝔼 x, (2 * R * (1 + ∑ a, E a * fwdDiff (s a) φ x) +
        -(R ^ 2) * (twoPhase εh εi S x)⁻¹) = R := by
      simp only [expect_add_distrib, ← mul_expect, expect_sum_comm, expect_fwdDiff, mul_zero,
        sum_const_zero, Fintype.expect_const]
      linear_combination -R * hR
    rw [← h1]
    refine expect_le_expect fun x _ => ?_
    have h2 : 0 ≤ twoPhase εh εi S x *
        ∑ a, (E a + fwdDiff (s a) φ x - R * (twoPhase εh εi S x)⁻¹ * E a) ^ 2 :=
      mul_nonneg (hε x).le (sum_nonneg fun _ _ => sq_nonneg _)
    have h3 : ∑ a, (E a + fwdDiff (s a) φ x - R * (twoPhase εh εi S x)⁻¹ * E a) ^ 2 =
        ∑ a, (E a + fwdDiff (s a) φ x) ^ 2 -
          2 * (R * (twoPhase εh εi S x)⁻¹) * (∑ a, E a ^ 2 + ∑ a, E a * fwdDiff (s a) φ x) +
          (R * (twoPhase εh εi S x)⁻¹) ^ 2 * ∑ a, E a ^ 2 := by
      rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by ring
    rw [h3, hE] at h2
    have h4 := mul_inv_cancel₀ (hε x).ne'
    refine sub_nonneg.1 (h2.trans (le_of_eq ?_))
    linear_combination (-2 * R * (1 + ∑ a, E a * fwdDiff (s a) φ x) +
      R ^ 2 * (twoPhase εh εi S x)⁻¹) * h4
  · refine (effective_le_energy s (fun x => (hε x).le) E 0).trans (le_of_eq ?_)
    rw [← expect_twoPhase]
    simp [energy, fwdDiff, hE]

omit [DecidableEq G] in
/-- If the coefficient is invariant in the direction `b`, the effective quadratic form in this
direction is the mean of the coefficient. -/
theorem effective_eq_expect (s : ι → G) {ε : G → ℝ} (hε : ∀ x, 0 ≤ ε x) {b : ι}
    (hb : ∀ x, ε (x + s b) = ε x) : effective s ε (Pi.single b 1) = 𝔼 x, ε x := by
  refine le_antisymm ((effective_le_energy s hε _ 0).trans (le_of_eq ?_)) (le_ciInf fun φ => ?_)
  · simp [energy, fwdDiff, Pi.single_apply]
  have h0 : 𝔼 x, ε x * fwdDiff (s b) φ x = 0 := by
    rw [expect_mul_fwdDiff]
    refine expect_eq_zero fun x _ => ?_
    have h := hb (x + -s b)
    rw [neg_add_cancel_right] at h
    rw [fwdDiff, ← h, sub_self, zero_mul]
  have h1 : 𝔼 x, (ε x + 2 * (ε x * fwdDiff (s b) φ x)) = 𝔼 x, ε x := by
    rw [expect_add_distrib, ← mul_expect, h0, mul_zero, add_zero]
  rw [← h1]
  refine expect_le_expect fun x _ => ?_
  have h2 := single_le_sum (f := fun a => ((Pi.single b 1 : ι → ℝ) a + fwdDiff (s a) φ x) ^ 2)
    (fun a _ => sq_nonneg _) (mem_univ b)
  simp only [Pi.single_eq_same] at h2
  nlinarith [mul_le_mul_of_nonneg_left h2 (hε x),
    mul_nonneg (hε x) (sq_nonneg (fwdDiff (s b) φ x))]

/-! ## The periodic grid -/

section Grid

variable {d n : ℕ}

/-- The unit steps of the periodic grid with cells `Fin d → ZMod n`. -/
def gridStep (d n : ℕ) (a : Fin d) : Fin d → ZMod n := Pi.single a 1

variable [NeZero n]

/-- The unit steps generate the grid. -/
theorem closure_gridStep : AddSubgroup.closure (Set.range (gridStep d n)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rw [← univ_sum_single x]
  refine AddSubgroup.sum_mem _ fun a _ => ?_
  have h : (Pi.single a (x a) : Fin d → ZMod n) = (x a).val • gridStep d n a := by
    rw [gridStep, ← Pi.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [h]
  exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self a)) _

/-- **Hashin-Shtrikman bounds on the periodic grid**, for every phase arrangement `S`, for the
average of the effective quadratic form over the `d` coordinate directions. -/
theorem grid_hashinShtrikman [NeZero d] {εh εi : ℝ} (hh : 0 < εh) (hi : εh < εi)
    (S : Finset (Fin d → ZMod n)) :
    εh + volumeFraction S / (1 / (εi - εh) + (1 - volumeFraction S) / (d * εh)) ≤
        (∑ a, effective (gridStep d n) (twoPhase εh εi S) (Pi.single a 1)) / d ∧
      (∑ a, effective (gridStep d n) (twoPhase εh εi S) (Pi.single a 1)) / d ≤
        εi + (1 - volumeFraction S) / (1 / (εh - εi) + volumeFraction S / (d * εi)) := by
  have h1 := hashinShtrikman_le_average (gridStep d n) hh hi S
  have h2 := average_le_hashinShtrikman (closure_gridStep (d := d) (n := n)) hh hi S
  rw [Fintype.card_fin] at h1 h2
  rw [hashinShtrikman, sub_sub_cancel] at h2
  exact ⟨h1, h2⟩

/-- **Hashin-Shtrikman bounds for the effective tensor.** On the periodic grid the trace of the
effective matrix, divided by `d`, satisfies the bounds. That this matrix is symmetric and represents
the effective quadratic form is `effectiveMatrix_isSymm` and `effective_eq_effectiveMatrix`. -/
theorem grid_trace_effectiveMatrix [NeZero d] {εh εi : ℝ} (hh : 0 < εh) (hi : εh < εi)
    (S : Finset (Fin d → ZMod n)) :
    hashinShtrikman d εh εi (volumeFraction S) ≤
        (effectiveMatrix (gridStep d n) (twoPhase εh εi S)).trace / d ∧
      (effectiveMatrix (gridStep d n) (twoPhase εh εi S)).trace / d ≤
        hashinShtrikman d εi εh (1 - volumeFraction S) := by
  have h1 := hashinShtrikman_le_average (gridStep d n) hh hi S
  have h2 := average_le_hashinShtrikman (closure_gridStep (d := d) (n := n)) hh hi S
  rw [Fintype.card_fin] at h1 h2
  rw [trace_effectiveMatrix _ fun x => (twoPhase_pos hh (hh.trans hi) S x).le]
  exact ⟨h1, h2⟩

/-- **Hashin-Shtrikman bounds in dimension three**, as Maxwell-Garnett expressions. The lower bound
has the phase `εh` as host, the upper bound the phase `εi`. For `εh = εi` both are equalities. -/
theorem grid_maxwellGarnett {εh εi : ℝ} (hh : 0 < εh) (hi : εh ≤ εi)
    (S : Finset (Fin 3 → ZMod n)) :
    maxwellGarnett εh εi (volumeFraction S) ≤
        (∑ a, effective (gridStep 3 n) (twoPhase εh εi S) (Pi.single a 1)) / 3 ∧
      (∑ a, effective (gridStep 3 n) (twoPhase εh εi S) (Pi.single a 1)) / 3 ≤
        maxwellGarnett εi εh (1 - volumeFraction S) := by
  rcases hi.eq_or_lt with rfl | hi
  · have h1 : ∀ a : Fin 3, effective (gridStep 3 n) (twoPhase εh εh S) (Pi.single a 1) = εh :=
      fun a => by
        rw [effective_eq_expect _ (fun x => (twoPhase_pos hh hh S x).le) fun x => by
          simp [twoPhase], expect_twoPhase, voigtModulus]
        ring
    have h2 : ∀ f, maxwellGarnett εh εh f = εh := fun f => by
      rw [maxwellGarnett]
      field_simp
      ring
    simp only [h1, h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    constructor <;> push_cast <;> linarith
  have hf0 := volumeFraction_nonneg S
  have hf1 := volumeFraction_le_one S
  have hi0 := hh.trans hi
  have h1 := hashinShtrikman_le_average (gridStep 3 n) hh hi S
  have h2 := average_le_hashinShtrikman (closure_gridStep (d := 3) (n := n)) hh hi S
  rw [Fintype.card_fin, hashinShtrikman_three hh hi0 hi.ne' hf0 hf1] at h1
  rw [Fintype.card_fin, hashinShtrikman_three hi0 hh hi.ne (sub_nonneg.2 hf1)
    (sub_le_self 1 hf0)] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-! ## Laminates -/

/-- The laminate with layers normal to the axis `a`: the cells whose coordinate `a` is in `T`. -/
def layers (a : Fin d) (T : Finset (ZMod n)) : Finset (Fin d → ZMod n) := {x | x a ∈ T}

/-- The mean over the grid of a function of one coordinate is its mean over the coordinate. -/
theorem expect_coord (a : Fin d) (g : ZMod n → ℝ) :
    𝔼 x : Fin d → ZMod n, g (x a) = 𝔼 i, g i := by
  have h1 : ∀ i : ZMod n, 𝔼 x : Fin d → ZMod n, g (x a + i) = 𝔼 x : Fin d → ZMod n, g (x a) :=
    fun i => by simpa using expect_shift (Pi.single a i) fun x : Fin d → ZMod n => g (x a)
  have h2 : ∀ x : Fin d → ZMod n, 𝔼 i, g (x a + i) = 𝔼 i, g i := fun x => by
    simpa only [add_comm] using expect_shift (x a) g
  calc 𝔼 x : Fin d → ZMod n, g (x a)
      = 𝔼 i : ZMod n, 𝔼 x : Fin d → ZMod n, g (x a + i) := by
        simp only [h1, Fintype.expect_const]
    _ = 𝔼 x : Fin d → ZMod n, 𝔼 i : ZMod n, g (x a + i) := expect_comm _ _ _
    _ = 𝔼 i, g i := by simp only [h2, Fintype.expect_const]

/-- The coefficient of a laminate depends only on the coordinate `a`. -/
theorem twoPhase_layers (εh εi : ℝ) (a : Fin d) (T : Finset (ZMod n)) (x : Fin d → ZMod n) :
    twoPhase εh εi (layers a T) x = twoPhase εh εi T (x a) := by
  simp [twoPhase, layers]

/-- The volume fraction of a laminate is the fraction of its layers. -/
theorem volumeFraction_layers (a : Fin d) (T : Finset (ZMod n)) :
    volumeFraction (layers a T) = volumeFraction T := by
  rw [← expect_phase, ← expect_phase, ← expect_coord a]
  simp [phase, layers]

/-- A periodic function of mean zero is a difference. -/
theorem exists_fwdDiff_eq {h : ZMod n → ℝ} (hh : 𝔼 i, h i = 0) :
    ∃ u : ZMod n → ℝ, ∀ i, fwdDiff 1 u i = h i := by
  have hs : AddSubgroup.closure (Set.range fun _ : Unit => (1 : ZMod n)) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    rw [← ZMod.natCast_zmod_val x, ← nsmul_one]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self ())) _
  obtain ⟨g, hg⟩ := exists_divergence_eq hs (ε := fun _ => 1) (fun _ => one_pos) hh
  refine ⟨fun i => -fwdDiff 1 g (i + -1), fun i => ?_⟩
  rw [← hg i]
  simp only [fwdDiff, univ_unique, sum_singleton, one_mul, add_neg_cancel_right]
  ring

/-- **The laminate attains the lower Wiener bound** in the direction normal to the layers. -/
theorem effective_layers_normal {εh εi : ℝ} (hh : 0 < εh) (hi : 0 < εi) (a : Fin d)
    (T : Finset (ZMod n)) :
    effective (gridStep d n) (twoPhase εh εi (layers a T)) (Pi.single a 1) =
      reussModulus εh εi (volumeFraction (layers a T)) := by
  refine le_antisymm ?_ (wiener_bounds (gridStep d n) hh hi (layers a T)
    (by simp [Pi.single_apply])).1
  have hε := twoPhase_pos hh hi T
  rw [volumeFraction_layers]
  set R := reussModulus εh εi (volumeFraction T)
  have hR : R * 𝔼 i, (twoPhase εh εi T i)⁻¹ = 1 := reussModulus_mul_expect_inv hh hi T
  obtain ⟨u, hu⟩ := exists_fwdDiff_eq (h := fun i => R * (twoPhase εh εi T i)⁻¹ - 1) (by
    rw [expect_sub_distrib, ← mul_expect, hR, Fintype.expect_const, sub_self])
  refine (effective_le_energy _ (fun x => (twoPhase_pos hh hi _ x).le) _ fun x => u (x a)).trans
    (le_of_eq ?_)
  have h1 : ∀ x : Fin d → ZMod n, twoPhase εh εi (layers a T) x * ∑ b,
      ((Pi.single a 1 : Fin d → ℝ) b + fwdDiff (gridStep d n b) (fun x => u (x a)) x) ^ 2 =
      R * (R * (twoPhase εh εi T (x a))⁻¹) := fun x => by
    rw [sum_eq_single a]
    · have h2 := hu (x a)
      rw [fwdDiff] at h2
      simp only [fwdDiff, gridStep, Pi.add_apply, Pi.single_eq_same, h2, twoPhase_layers]
      have h3 := (hε (x a)).ne'
      field_simp
      ring
    · intro b _ hb
      simp [fwdDiff, gridStep, hb, hb.symm]
    · simp
  rw [energy, expect_congr rfl fun x _ => h1 x, ← mul_expect,
    expect_coord a fun i => R * (twoPhase εh εi T i)⁻¹, ← mul_expect, hR, mul_one]

/-- **The laminate attains the upper Wiener bound** in the directions along the layers. -/
theorem effective_layers_tangent {εh εi : ℝ} (hh : 0 < εh) (hi : 0 < εi) {a b : Fin d}
    (hb : b ≠ a) (T : Finset (ZMod n)) :
    effective (gridStep d n) (twoPhase εh εi (layers a T)) (Pi.single b 1) =
      voigtModulus εh εi (volumeFraction (layers a T)) := by
  rw [effective_eq_expect _ (fun x => (twoPhase_pos hh hi _ x).le), expect_twoPhase]
  intro x
  simp [twoPhase_layers, gridStep, hb.symm]

/-- In the laminate with one of two layers filled the volume fraction is `1/2`. -/
theorem volumeFraction_half_layers :
    volumeFraction (layers (0 : Fin 3) ({0} : Finset (ZMod 2))) = 1 / 2 := by
  rw [volumeFraction_layers]
  simp [volumeFraction]

/-- The upper three-dimensional Hashin-Shtrikman bound for the coefficients `1` and `4` and volume
fraction `1/2` is `16/7`. The lower one is `2` (`maxwellGarnett_one_four_half_eq_two`). -/
theorem maxwellGarnett_four_one_half : maxwellGarnett 4 1 (1 - 1 / 2) = 16 / 7 := by
  norm_num [maxwellGarnett]

/-- The effective value normal to the layers of the half-filled laminate is `8/5`. -/
theorem effective_half_layers_normal :
    effective (gridStep 3 2) (twoPhase 1 4 (layers 0 {0})) (Pi.single 0 1) = 8 / 5 := by
  rw [effective_layers_normal one_pos four_pos, volumeFraction_half_layers]
  norm_num [reussModulus]

/-- The effective value along the layers of the half-filled laminate is `5/2`. -/
theorem effective_half_layers_tangent {b : Fin 3} (hb : b ≠ 0) :
    effective (gridStep 3 2) (twoPhase 1 4 (layers 0 {0})) (Pi.single b 1) = 5 / 2 := by
  rw [effective_layers_tangent one_pos four_pos hb, volumeFraction_half_layers]
  norm_num [voigtModulus]

/-- **The Hashin-Shtrikman bounds hold for the average and not for each direction.** On the grid
with two cells in each of three directions take the laminate with one layer of coefficient `4` and
one layer of coefficient `1`. Normal to the layers the effective value is below the lower bound of
`grid_maxwellGarnett`, and along the layers it is above the upper bound. The values are
`8/5 < 2` and `16/7 < 5/2`. -/
theorem laminate_example :
    let S : Finset (Fin 3 → ZMod 2) := layers 0 {0}
    effective (gridStep 3 2) (twoPhase 1 4 S) (Pi.single 0 1) <
        maxwellGarnett 1 4 (volumeFraction S) ∧
      ∀ b : Fin 3, b ≠ 0 → maxwellGarnett 4 1 (1 - volumeFraction S) <
        effective (gridStep 3 2) (twoPhase 1 4 S) (Pi.single b 1) := by
  intro S
  refine ⟨?_, fun b hb => ?_⟩
  · rw [effective_half_layers_normal, volumeFraction_half_layers,
      maxwellGarnett_one_four_half_eq_two]
    norm_num
  · rw [effective_half_layers_tangent hb, volumeFraction_half_layers, maxwellGarnett_four_one_half]
    norm_num

/-- The effective matrix of the laminate of `laminate_example` is positive definite. -/
example : (effectiveMatrix (gridStep 3 2) (twoPhase 1 4 (layers 0 {0}))).PosDef :=
  effectiveMatrix_posDef _ (twoPhase_pos one_pos four_pos _)

end Grid

end SKEFTHawking.Metamaterial.FinitePeriodicComposite
