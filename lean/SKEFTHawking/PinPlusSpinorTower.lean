import SKEFTHawking.PinPlusSpectralResponse

/-!
# Cauchy data and the signed polynomial spinor tower

Split five variables into one normal coordinate and four tangential coordinates. For a
constant-coefficient first-order system with invertible normal symbol, restriction gives a
linear equivalence between degree-`n` formal solutions and arbitrary degree-`n` tangential
spinor polynomials. Counting their monomials recovers the multiplicity used by the Abel sum.

Simultaneous negation acts on solutions with parity `(-1)^n`. Multiplying the evaluated
polynomial by a linear coordinate action reverses this parity. We count the two sectors
assuming the spectral convention that the multiplied branch is positive.

The four-component carrier and the branch convention are inputs. We do not construct
Clifford generators, prove that spherical restriction and multiplication give injective
maps into eigenspaces of eigenvalues `±(n+2)`, prove completeness, or identify a physical lift.
-/

namespace SKEFTHawking.PinPlusSpinorTower

open PinPlusSpectralResponse

noncomputable section

/-- Four complex components per monomial. -/
abbrev Spinor := Fin 4 → ℂ

/-- An unordered multiset of coordinate indices represents a monomial with repetitions. -/
abbrev Data (m : ℕ) := Sym (Fin 4) m → Spinor

/-- Coefficients of normal degree `k` and tangential degree `m`.
The lifted equality restricts the array to total degree `n`. -/
abbrev Layers (n : ℕ) := ∀ k m : ℕ, PLift (k + m = n) → Data m

/-- Coefficients of `∑ᵢ Aᵢ ∂ᵢ` on tangential polynomials. The multiplicity of `i` in
the input monomial `s.cons i` is one more than its multiplicity in the output monomial. -/
def tangential (A : Fin 4 → Module.End ℂ Spinor) (m : ℕ) :
    Data (m + 1) →ₗ[ℂ] Data m :=
  LinearMap.pi fun s ↦ ∑ i : Fin 4,
    (((s : Multiset (Fin 4)).count i + 1 : ℂ) • (A i).comp (LinearMap.proj (s.cons i)))

variable (A : Fin 4 → Module.End ℂ Spinor) (n : ℕ)

/-- Each equation states the vanishing of the coefficient of normal degree `k`
and tangential degree `m` in the first-order system. -/
def solutions : Submodule ℂ (Layers n) where
  carrier := {u | ∀ k m (h : k + 1 + m = n),
    (k + 1 : ℂ) • u (k + 1) m ⟨h⟩ =
      tangential A m (u k (m + 1) ⟨by omega⟩)}
  zero_mem' := by intro k m h; simp
  add_mem' := by
    intro u v hu hv k m h
    simp only [Pi.add_apply, smul_add, map_add, hu k m h, hv k m h]
  smul_mem' := by
    intro c u hu k m h
    simp only [Pi.smul_apply, map_smul]
    rw [smul_comm, hu k m h]

/-- Solve for the normal derivative when the coefficient of that derivative is invertible. -/
def normalForm (N : Spinor ≃ₗ[ℂ] Spinor) (G : Fin 4 → Module.End ℂ Spinor) :
    Fin 4 → Module.End ℂ Spinor :=
  fun i ↦ -(N.symm.toLinearMap.comp (G i))

/-- Before normalizing, these are precisely the coefficients of
`N ∂ₜ u + ∑ᵢ Gᵢ ∂ᵢ u = 0`. This includes the flat Dirac equation when the matrices
are Clifford generators. Only invertibility of the normal generator is used. -/
theorem mem_solutions_iff_dirac (N : Spinor ≃ₗ[ℂ] Spinor)
    (G : Fin 4 → Module.End ℂ Spinor) (u : Layers n) :
    u ∈ solutions (normalForm N G) n ↔ ∀ k m (h : k + 1 + m = n) (s : Sym (Fin 4) m),
      N ((k + 1 : ℂ) • u (k + 1) m ⟨h⟩ s) +
        ∑ i : Fin 4, ((s : Multiset (Fin 4)).count i + 1 : ℂ) •
          G i (u k (m + 1) ⟨by omega⟩ (s.cons i)) = 0 := by
  change (∀ k m (h : k + 1 + m = n),
    (k + 1 : ℂ) • u (k + 1) m ⟨h⟩ =
      tangential (normalForm N G) m (u k (m + 1) ⟨by omega⟩)) ↔ _
  refine forall_congr' fun k ↦ forall_congr' fun m ↦ forall_congr' fun h ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun s ↦ ?_
  rw [← N.injective.eq_iff, eq_neg_iff_add_eq_zero.symm]
  simp [tangential, normalForm, LinearMap.sum_apply, Finset.sum_neg_distrib]

/-- Recursively recover all coefficients from the constant normal layer. -/
def extend (v : Data n) : Layers n
  | 0, m, ⟨h⟩ => (show n = m by omega) ▸ v
  | k + 1, m, ⟨h⟩ =>
    (k + 1 : ℂ)⁻¹ • tangential A m (extend v k (m + 1) ⟨by omega⟩)

theorem extend_mem (v : Data n) : extend A n v ∈ solutions A n := by
  intro k m h
  rw [extend, smul_inv_smul₀ (by exact_mod_cast Nat.succ_ne_zero k : (k + 1 : ℂ) ≠ 0)]

/-- Restriction to the hyperplane of zero normal coordinate. -/
def restrict : solutions A n →ₗ[ℂ] Data n where
  toFun u := u.val 0 n ⟨Nat.zero_add n⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Uniqueness propagates from layer zero because each normal multiplier is nonzero. -/
theorem restrict_injective : Function.Injective (restrict A n) := by
  intro u v h
  apply Subtype.ext
  funext k
  induction k with
  | zero =>
    funext m hm
    obtain ⟨hm⟩ := hm
    have he : m = n := by omega
    subst m
    exact h
  | succ k ih =>
    funext m hm
    obtain ⟨hm⟩ := hm
    apply (smul_right_injective (Data m)
      (show (k + 1 : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero k))
    dsimp only
    rw [u.property k m hm, v.property k m hm, ih]

/-- The normal initial value problem is a linear equivalence. -/
def cauchyEquiv : solutions A n ≃ₗ[ℂ] Data n :=
  LinearEquiv.ofBijective (restrict A n) ⟨restrict_injective A n, fun v ↦
    ⟨⟨extend A n v, extend_mem A n v⟩, by
      change extend A n v 0 n ⟨Nat.zero_add n⟩ = v
      rw [extend]⟩⟩

/-- Count free data by stars and bars, independently of the tangential matrices. -/
theorem finrank_solutions :
    Module.finrank ℂ (solutions A n) = 4 * (n + 3).choose 3 := by
  rw [(cauchyEquiv A n).finrank_eq]
  unfold Data Spinor
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Sym.card_sym_eq_choose]
  rw [show 4 + n - 1 = n + 3 by omega, Nat.choose_symm_add, mul_comm]

/-- The real cubic in the spectral series counts formal solutions at every degree. -/
theorem multiplicity_eq_finrank :
    PinPlusSpectralResponse.multiplicity n = (Module.finrank ℂ (solutions A n) : ℝ) := by
  rw [multiplicity_eq_choose, finrank_solutions]
  push_cast
  rfl

/-- Pull back a coefficient array by simultaneous negation of all five variables.
The normal power contributes `k` signs and each occurrence in the multiset contributes one. -/
def negateVariables (u : Layers n) : Layers n :=
  fun k m h s ↦ ((-1 : ℂ) ^ k *
    ((s : Multiset (Fin 4)).map (Function.const (Fin 4) (-1 : ℂ))).prod) • u k m h s

theorem negateVariables_eq (u : Layers n) :
    negateVariables n u = (-1 : ℂ) ^ n • u := by
  funext k m h s
  simp only [negateVariables, Multiset.map_const, Multiset.prod_replicate, Sym.card_coe,
    ← pow_add, h.down, Pi.smul_apply]

/-- Antipodal pullback on the polynomial solution space, without a choice of lift. -/
def antipodal : Module.End ℂ (solutions A n) where
  toFun u := ⟨negateVariables n u.val, by
    rw [negateVariables_eq]
    exact (solutions A n).smul_mem _ u.property⟩
  map_add' u v := by
    apply Subtype.ext
    simp [negateVariables_eq, smul_add]
  map_smul' c u := by
    apply Subtype.ext
    simp [negateVariables_eq, smul_comm c]

theorem antipodal_eq : antipodal A n = (-1 : ℂ) ^ n • LinearMap.id := by
  apply LinearMap.ext
  intro u
  exact Subtype.ext (negateVariables_eq n u.val)

/-- With the prescribed lowest eigenvalue sign, the signed coefficient in the Abel
series is the trace of the signed pullback on formal polynomial solutions. -/
theorem signedMultiplicity_eq_trace (l : PinPlusSpectralResponse.Lift) :
    (signedMultiplicity l n : ℂ) =
      LinearMap.trace ℂ (solutions A n) ((l.firstSign : ℂ) • antipodal A n) := by
  have : Module.Finite ℂ (solutions A n) := Module.Finite.equiv (cauchyEquiv A n).symm
  rw [antipodal_eq, map_smul, map_smul, LinearMap.trace_id, signedMultiplicity,
    multiplicity_eq_finrank A]
  push_cast
  simp only [smul_eq_mul, mul_assoc]

/-- Evaluate the homogeneous polynomial at normal coordinate `t` and tangential point `x`. -/
def eval (u : Layers n) (t : ℂ) (x : Fin 4 → ℂ) : Spinor :=
  ∑ k : Fin (n + 1), ∑ s : Sym (Fin 4) (n - k.val),
    (t ^ k.val * ((s : Multiset (Fin 4)).map x).prod) •
      u k.val (n - k.val) ⟨Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)⟩ s

/-- The coefficient pullback implements actual substitution on values. -/
theorem eval_negateVariables (u : Layers n) (t : ℂ) (x : Fin 4 → ℂ) :
    eval n (negateVariables n u) t x = eval n u (-t) (-x) := by
  unfold eval
  rw [show -x = fun i ↦ Function.const (Fin 4) (-1 : ℂ) i * x i by ext; simp]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  unfold negateVariables
  rw [neg_pow t, Multiset.prod_map_mul, smul_smul]
  congr 1
  ring

theorem eval_neg (u : Layers n) (t : ℂ) (x : Fin 4 → ℂ) :
    eval n u (-t) (-x) = (-1 : ℂ) ^ n • eval n u t x := by
  rw [← eval_negateVariables, negateVariables_eq]
  simp only [eval, Pi.smul_apply, Finset.smul_sum, smul_comm _ ((-1 : ℂ) ^ n)]

/-- Multiplication by any linear coordinate action (in particular Clifford multiplication)
gives the opposite parity. No spherical eigenvalue identification is used. -/
theorem eval_partner_neg (u : Layers n) (t : ℂ) (x : Fin 4 → ℂ)
    (R : (ℂ × (Fin 4 → ℂ)) →ₗ[ℂ] Module.End ℂ Spinor) :
    R (-t, -x) (eval n u (-t) (-x)) = (-1 : ℂ) ^ (n + 1) • R (t, x) (eval n u t x) := by
  rw [show (-t, -x) = -(t, x) by rfl, map_neg, eval_neg, LinearMap.neg_apply, map_smul,
    pow_succ, mul_smul, neg_one_smul, smul_neg]

private theorem scalar_sector (T : Module.End ℂ (solutions A n)) (c e : ℂ)
    (h : T = c • LinearMap.id) :
    Module.finrank ℂ (T.eigenspace e) = if c = e then Module.finrank ℂ (solutions A n)
      else 0 := by
  split
  next he =>
    have htop : T.eigenspace e = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro x
      rw [Module.End.mem_eigenspace_iff, h, he]
      rfl
    rw [htop, finrank_top]
  next he =>
    have hbot : T.eigenspace e = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [Module.End.mem_eigenspace_iff, h, LinearMap.smul_apply, LinearMap.id_apply] at hx
      by_contra hx0
      exact he (smul_left_injective ℂ hx0 hx)
    rw [hbot, finrank_bot]

/-- On two formal copies of the coefficient space, give the positive branch the
coordinate-multiplied parity and the negative branch the original parity. Keeping parity
`-l.firstSign` then gives the signed tower as positive minus negative dimension. -/
theorem signedMultiplicity_eq_sector_difference (l : PinPlusSpectralResponse.Lift) :
    signedMultiplicity l n =
      (Module.finrank ℂ ((-antipodal A n).eigenspace (-(l.firstSign : ℂ))) : ℝ) -
        (Module.finrank ℂ ((antipodal A n).eigenspace (-(l.firstSign : ℂ))) : ℝ) := by
  have h : -antipodal A n = -((-1 : ℂ) ^ n) • LinearMap.id := by
    rw [antipodal_eq]
    exact (neg_smul ((-1 : ℂ) ^ n) (LinearMap.id : Module.End ℂ (solutions A n))).symm
  rw [scalar_sector A n _ _ _ h, scalar_sector A n _ _ _ (antipodal_eq A n),
    signedMultiplicity, multiplicity_eq_finrank A]
  rcases neg_one_pow_eq_or ℝ n with hp | hp <;>
    have hc := congrArg Complex.ofReal hp <;> push_cast at hc <;>
    cases l <;> norm_num [PinPlusSpectralResponse.Lift.firstSign, hp, hc]

end

end SKEFTHawking.PinPlusSpinorTower
