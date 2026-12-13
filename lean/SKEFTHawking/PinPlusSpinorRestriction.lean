import SKEFTHawking.PinPlusSpinorTower

/-!
# Restriction of the polynomial spinor tower to the real four-sphere

The equator alone recovers all tangential Cauchy data. Scaling reduces evaluation on a
positive integer grid to evaluation on the equator. Polynomial uniqueness over this grid
then recovers each coefficient, and the normal recurrence determines every layer.

The five Clifford matrices give the two signs of the angular equation directly on
formal polynomial jets. Identification with an intrinsic spherical Dirac operator,
completeness of the modes and the physical choice of lift remain separate inputs.
-/

namespace SKEFTHawking.PinPlusSpinorRestriction

open PinPlusSpinorTower

noncomputable section

/-- The real unit four-sphere, split into normal and tangential coordinates. -/
abbrev UnitSphere := {p : ℝ × (Fin 4 → ℝ) // p.1 ^ 2 + ∑ i, p.2 i ^ 2 = 1}

variable (A : Fin 4 → Module.End ℂ Spinor) (n : ℕ)

/-- Restrict the homogeneous polynomial to real points of the unit sphere. -/
def sphereRestriction : solutions A n →ₗ[ℂ] (UnitSphere → Spinor) where
  toFun u p := eval n u.val p.val.1 (fun i ↦ p.val.2 i)
  map_add' u v := by
    funext p
    simp only [eval, Submodule.coe_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    funext p
    simp only [eval, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

private def component (d : Data n) (j : Fin 4) : MvPolynomial (Fin 4) ℂ :=
  ∑ s : Sym (Fin 4) n, MvPolynomial.monomial (s : Multiset (Fin 4)).toFinsupp (d s j)

private theorem component_coeff (d : Data n) (j : Fin 4) (s : Sym (Fin 4) n) :
    MvPolynomial.coeff (s : Multiset (Fin 4)).toFinsupp (component n d j) = d s j := by
  simp [component, MvPolynomial.coeff_sum, Multiset.toFinsupp.injective.eq_iff, Sym.coe_inj]

private theorem component_eval (d : Data n) (j : Fin 4) (x : Fin 4 → ℂ) :
    MvPolynomial.eval x (component n d j) =
      ∑ s : Sym (Fin 4) n, ((s : Multiset (Fin 4)).map x).prod * d s j := by
  rw [component, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MvPolynomial.eval_monomial, Finset.prod_multiset_map_count, mul_comm]
  rfl

private theorem eval_zero (u : solutions A n) (j : Fin 4) (x : Fin 4 → ℂ) :
    eval n u.val 0 x j = MvPolynomial.eval x (component n (restrict A n u) j) := by
  unfold eval
  rw [Finset.sum_eq_single (0 : Fin (n + 1)), component_eval]
  · simp [Finset.sum_apply, restrict]
    rfl
  · intro k _ hk
    have h : k.val ≠ 0 := fun e ↦ hk (Fin.ext e)
    simp [zero_pow h]
  · simp

private theorem component_scale (d : Data n) (j : Fin 4) (x : Fin 4 → ℂ) (c : ℂ) :
    MvPolynomial.eval (fun i ↦ c * x i) (component n d j) =
      c ^ n * MvPolynomial.eval x (component n d j) := by
  rw [component_eval, component_eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Multiset.prod_map_mul]
  simp [mul_assoc]

private theorem grid_eq (u v : solutions A n) (h : sphereRestriction A n u =
    sphereRestriction A n v) (j : Fin 4) (b : Fin 4 → ℕ) :
    let x := fun i ↦ (((b i).succ : ℝ) : ℂ)
    MvPolynomial.eval x (component n (restrict A n u) j) =
      MvPolynomial.eval x (component n (restrict A n v) j) := by
  let y : Fin 4 → ℝ := fun i ↦ (b i).succ
  let r := Real.sqrt (∑ i, y i ^ 2)
  have hr : 0 < ∑ i, y i ^ 2 := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    unfold y
    positivity
  have hr' : 0 < r := Real.sqrt_pos.mpr hr
  have he : (0 : ℝ) ^ 2 + ∑ i, (y i / r) ^ 2 = 1 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, div_pow,
      ← Finset.sum_div]
    rw [show r ^ 2 = ∑ i, y i ^ 2 from Real.sq_sqrt hr.le, div_self hr.ne']
  let z : Fin 4 → ℂ := fun i ↦ ((y i / r : ℝ) : ℂ)
  have hp := congrFun (congrFun h ⟨(0, fun i ↦ y i / r), he⟩) j
  change eval n u.val ((0 : ℝ) : ℂ) z j = eval n v.val ((0 : ℝ) : ℂ) z j at hp
  rw [Complex.ofReal_zero, eval_zero, eval_zero] at hp
  have hx : (fun i ↦ (((b i).succ : ℝ) : ℂ)) = (fun i ↦ (r : ℂ) * z i) := by
    funext i
    change (y i : ℂ) = (r : ℂ) * ((y i / r : ℝ) : ℂ)
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hr'.ne']
  dsimp only
  rw [hx, component_scale, component_scale, hp]

/-- A formal solution is determined already by the equator of the real sphere. -/
theorem sphereRestriction_injective : Function.Injective (sphereRestriction A n) := by
  intro u v h
  apply restrict_injective A n
  funext s j
  let f : ℕ → ℂ := fun k ↦ ((k.succ : ℝ) : ℂ)
  have hf : Function.Injective f := by
    intro k m he
    unfold f at he
    exact Nat.succ.inj (by exact_mod_cast he)
  have he : component n (restrict A n u) j = component n (restrict A n v) j := by
    apply MvPolynomial.funext_set (fun _ ↦ Set.range f)
      (fun _ ↦ Set.infinite_range_of_injective hf)
    intro x hx
    choose b hb using (show ∀ i, ∃ k, f k = x i from fun i ↦ hx i (Set.mem_univ i))
    rw [← show (fun i ↦ f (b i)) = x from funext hb]
    exact grid_eq A n u v h j b
  rw [← component_coeff n (restrict A n u) j s, ← component_coeff n (restrict A n v) j s, he]

/-! ## Euclidean Clifford multiplication

The normal matrix is diag(1,1,-1,-1). In the four tangential directions the upper
block is `x₃ I - i (x₀ σ₁ + x₁ σ₂ + x₂ σ₃)`. Its lower partner is the adjugate,
which agrees with the Hermitian conjugate on real coordinates. This gives the
complex-linear extension of the Euclidean convention with positive Clifford square.
-/

private def act (t a b c d : ℂ) (u : Spinor) : Spinor :=
  ![t * u 0 + a * u 2 + b * u 3, t * u 1 + c * u 2 + d * u 3,
    d * u 0 - b * u 1 - t * u 2, a * u 1 - c * u 0 - t * u 3]

private theorem act_square (t a b c d : ℂ) (u : Spinor) :
    act t a b c d (act t a b c d u) = (t ^ 2 + (a * d - b * c)) • u := by
  funext i
  fin_cases i <;> simp [act, Matrix.cons_val] <;> ring

private def actLinear (t a b c d : ℂ) : Module.End ℂ Spinor where
  toFun := act t a b c d
  map_add' u v := by
    funext i
    fin_cases i <;> simp [act, Matrix.cons_val] <;> ring
  map_smul' z u := by
    funext i
    fin_cases i <;> simp [act, Matrix.cons_val] <;> ring

/-- Linear Clifford symbol in five coordinates, normal direction first. -/
def clifford : (ℂ × (Fin 4 → ℂ)) →ₗ[ℂ] Module.End ℂ Spinor where
  toFun p := actLinear p.1 (p.2 3 - Complex.I * p.2 2) (-p.2 1 - Complex.I * p.2 0)
    (p.2 1 - Complex.I * p.2 0) (p.2 3 + Complex.I * p.2 2)
  map_add' p q := by
    apply LinearMap.ext
    intro u
    funext i
    fin_cases i <;> simp [actLinear, act, Matrix.cons_val] <;> ring
  map_smul' z p := by
    apply LinearMap.ext
    intro u
    funext i
    fin_cases i <;> simp [actLinear, act, Matrix.cons_val] <;> ring

private theorem det_block (x : Fin 4 → ℂ) :
    (x 3 - Complex.I * x 2) * (x 3 + Complex.I * x 2)
      - (-x 1 - Complex.I * x 0) * (x 1 - Complex.I * x 0) = ∑ i, x i ^ 2 := by
  rw [Fin.sum_univ_four]
  linear_combination -(x 2 ^ 2 + x 0 ^ 2) * Complex.I_sq

/-- The positive Euclidean Clifford relation on the entire complexified vector space. -/
theorem clifford_square (p : ℂ × (Fin 4 → ℂ)) (u : Spinor) :
    clifford p (clifford p u) = (p.1 ^ 2 + ∑ i, p.2 i ^ 2) • u := by
  simp only [clifford, LinearMap.coe_mk, AddHom.coe_mk, actLinear, act_square, det_block]

/-- Invertible normal symbol in the polynomial recurrence. -/
def normalGenerator : Spinor ≃ₗ[ℂ] Spinor :=
  LinearEquiv.ofInvolutive (clifford (1, 0)) fun u ↦ by
    rw [clifford_square]
    simp

/-- Spatial coordinate symbols of the same Clifford map. -/
def tangentGenerator (i : Fin 4) : Module.End ℂ Spinor :=
  clifford (0, Pi.single i 1)

/-- The matrices for the normalized flat Dirac recurrence. -/
def diracMatrices : Fin 4 → Module.End ℂ Spinor :=
  normalForm normalGenerator tangentGenerator

/-- The five coordinate generators expand the same symbol used for radial multiplication. -/
theorem clifford_decompose (z : ℂ × (Fin 4 → ℂ)) :
    clifford z = z.1 • normalGenerator.toLinearMap + ∑ i, z.2 i • tangentGenerator i := by
  have h : z = z.1 • ((1, 0) : ℂ × (Fin 4 → ℂ)) +
      ∑ i, z.2 i • ((0, Pi.single i 1) : ℂ × (Fin 4 → ℂ)) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  exact (congrArg clifford h).trans (by rw [map_add, map_smul, map_sum]; simp_rw [map_smul]; rfl)

/-- Polarization includes the normal axis and all four spatial axes. -/
theorem clifford_anticomm (p q : ℂ × (Fin 4 → ℂ)) (u : Spinor) :
    clifford p (clifford q u) + clifford q (clifford p u) =
      (2 * (p.1 * q.1 + ∑ i, p.2 i * q.2 i)) • u := by
  have h := clifford_square (p + q) u
  have hs : (p + q).1 ^ 2 + ∑ i, (p + q).2 i ^ 2 =
      (p.1 ^ 2 + ∑ i, p.2 i ^ 2) + (q.1 ^ 2 + ∑ i, q.2 i ^ 2) +
        2 * (p.1 * q.1 + ∑ i, p.2 i * q.2 i) := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_sq, Finset.sum_add_distrib,
      mul_add, Finset.mul_sum, mul_assoc]
    ring
  rw [hs, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add,
    clifford_square, clifford_square] at h
  simp only [add_smul] at h
  exact add_left_cancel (a := (p.1 ^ 2 + ∑ i, p.2 i ^ 2) • u +
    (q.1 ^ 2 + ∑ i, q.2 i ^ 2) • u) (by simp only [add_smul]; rw [← h]; abel)

/-- Complexify the real sphere coordinates without changing their order. -/
def coords (p : UnitSphere) : ℂ × (Fin 4 → ℂ) := (p.val.1, fun i ↦ p.val.2 i)

/-- Radial Clifford multiplication squares to the identity on the unit sphere. -/
theorem clifford_involutive (p : UnitSphere) :
    Function.Involutive (clifford (coords p)) := by
  intro u
  rw [clifford_square]
  have h : (coords p).1 ^ 2 + ∑ i, (coords p).2 i ^ 2 = 1 := by
    simp only [coords, ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_add,
      p.property, Complex.ofReal_one]
  rw [h, one_smul]

/-- The partner map uses the same radial symbol that defines the Dirac recurrence
when `A = diracMatrices`. -/
def radialRestriction : solutions A n →ₗ[ℂ] (UnitSphere → Spinor) where
  toFun u p := clifford (coords p) (sphereRestriction A n u p)
  map_add' u v := by funext p; simp
  map_smul' c u := by funext p; simp

/-- Invert the pointwise Clifford action and recover the coefficients on the equator. -/
theorem radialRestriction_injective : Function.Injective (radialRestriction A n) := by
  intro u v h
  apply sphereRestriction_injective A n
  funext p
  exact (clifford_involutive p).injective (congrFun h p)

/-- Negation on the real sphere. -/
def antipode (p : UnitSphere) : UnitSphere :=
  ⟨-p.val, by simpa using p.property⟩

theorem sphereRestriction_antipode (u : solutions A n) (p : UnitSphere) :
    sphereRestriction A n u (antipode p) = (-1 : ℂ) ^ n • sphereRestriction A n u p := by
  simp only [sphereRestriction, LinearMap.coe_mk, AddHom.coe_mk, antipode, Prod.fst_neg,
    Prod.snd_neg, Pi.neg_apply, Complex.ofReal_neg]
  exact eval_neg n u.val _ (fun i ↦ p.val.2 i)

theorem radialRestriction_antipode (u : solutions A n) (p : UnitSphere) :
    radialRestriction A n u (antipode p) = (-1 : ℂ) ^ (n + 1) • radialRestriction A n u p := by
  have h : coords (antipode p) = -coords p := by ext <;> simp [coords, antipode]
  simp only [radialRestriction, LinearMap.coe_mk, AddHom.coe_mk, h, map_neg,
    sphereRestriction_antipode, LinearMap.neg_apply, map_smul, pow_succ, mul_smul,
    neg_one_smul, smul_neg]

/-! ## The signed angular operator on polynomial jets

At the algebraic level a jet records the value and five formal first derivatives of
an ambient spinor polynomial. The Clifford–Dirac and Euler contractions give the
angular expression `X∂ − E − 2` in the positive-square convention.
-/

/-- Value and formal derivatives at one ambient point. -/
structure Jet where
  value : Spinor
  dt : Spinor
  dx : Fin 4 → Spinor

variable (z : ℂ × (Fin 4 → ℂ))

/-- Clifford contraction of the five partials. -/
def Jet.flat (j : Jet) : Spinor :=
  normalGenerator j.dt + ∑ i, tangentGenerator i (j.dx i)

/-- Euler vector field applied to the polynomial. -/
def Jet.euler (j : Jet) : Spinor := z.1 • j.dt + ∑ i, z.2 i • j.dx i

/-- First-order Leibniz rule for multiplying a polynomial by `X = clifford z`. -/
def Jet.radial (j : Jet) : Jet where
  value := clifford z j.value
  dt := normalGenerator j.value + clifford z j.dt
  dx i := tangentGenerator i j.value + clifford z (j.dx i)

/-- The signed angular expression on an ambient jet. -/
def Jet.angular (j : Jet) : Spinor :=
  clifford z j.flat - j.euler z - (2 : ℂ) • j.value

private theorem tangent_square (i : Fin 4) (v : Spinor) :
    tangentGenerator i (tangentGenerator i v) = v := by
  unfold tangentGenerator
  rw [clifford_square]
  simp [Pi.single_apply]

private theorem tangent_comm (i : Fin 4) (v : Spinor) :
    tangentGenerator i (clifford z v) + clifford z (tangentGenerator i v) =
      (2 : ℂ) • z.2 i • v := by
  simpa [tangentGenerator, Pi.single_apply, mul_smul] using
    clifford_anticomm (0, Pi.single i 1) z v

private theorem normal_comm (v : Spinor) :
    normalGenerator (clifford z v) + clifford z (normalGenerator v) =
      (2 : ℂ) • z.1 • v := by
  change clifford (1, 0) (clifford z v) + clifford z (clifford (1, 0) v) = _
  simpa [mul_smul] using clifford_anticomm (1, 0) z v

theorem Jet.flat_radial (j : Jet) :
    (j.radial z).flat + clifford z j.flat = (2 : ℂ) • j.euler z + (5 : ℂ) • j.value := by
  have h : normalGenerator (normalGenerator j.value) = j.value := by
    change clifford (1, 0) (clifford (1, 0) j.value) = _
    rw [clifford_square]
    simp
  simp only [flat, radial, map_add, map_sum, h, tangent_square, Finset.sum_add_distrib]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ ↦ tangent_comm z i (j.dx i))
  rw [Finset.sum_add_distrib, ← Finset.smul_sum] at hs
  simp only [euler, smul_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← hs, ← normal_comm]
  module

theorem Jet.euler_radial (j : Jet) :
    (j.radial z).euler z = clifford z j.value + clifford z (j.euler z) := by
  simp only [euler, radial, smul_add, Finset.sum_add_distrib, map_add, map_sum, map_smul]
  conv_rhs => lhs; rw [clifford_decompose]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearEquiv.coe_coe]
  abel

theorem Jet.angular_pair (j : Jet) (hD : j.flat = 0) (hE : j.euler z = (n : ℂ) • j.value) :
    j.angular z = -((n : ℂ) + 2) • j.value ∧
    (j.radial z).angular z = ((n : ℂ) + 2) • clifford z j.value := by
  have h := j.flat_radial z
  rw [hD, map_zero, add_zero, hE] at h
  simp only [angular, hD, map_zero, hE, h, euler_radial, map_add, map_smul]
  simp only [radial]
  constructor <;> module

/-! ## Evaluation of the formal derivatives

For positive degree, both derivative arrays are homogeneous of degree one less.
A spatial derivative removes one copy of the chosen variable and counts its
multiplicity, exactly as in the tower recurrence.
-/

private def dtCoeffs (u : Layers (n + 1)) : Layers n :=
  fun k m h s ↦ (k + 1 : ℂ) • u (k + 1) m ⟨by have := h.down; omega⟩ s

private def dxCoeffs (u : Layers (n + 1)) (i : Fin 4) : Layers n :=
  fun k m h s ↦ ((s : Multiset (Fin 4)).count i + 1 : ℂ) •
    u k (m + 1) ⟨by have := h.down; omega⟩ (s.cons i)

/-- The formal first jet of a homogeneous spinor polynomial at `z`. -/
def polynomialJet : (m : ℕ) → Layers m → Jet
  | 0, u => ⟨eval 0 u z.1 z.2, 0, 0⟩
  | m + 1, u => ⟨eval (m + 1) u z.1 z.2, eval m (dtCoeffs m u) z.1 z.2,
      fun i ↦ eval m (dxCoeffs m u i) z.1 z.2⟩

theorem polynomialJet_value (u : Layers n) :
    (polynomialJet z n u).value = eval n u z.1 z.2 := by cases n <;> rfl

theorem polynomialJet_flat (u : solutions diracMatrices n) :
    (polynomialJet z n u.val).flat = 0 := by
  cases n with
  | zero => simp [polynomialJet, Jet.flat]
  | succ n =>
    have h := (mem_solutions_iff_dirac (n + 1) normalGenerator tangentGenerator u.val).mp u.property
    simp only [polynomialJet, Jet.flat, eval, dtCoeffs, dxCoeffs, map_sum, map_smul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))), ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro k _
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))), ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro s _
    have hk : k.val + 1 + (n - k.val) = n + 1 := by omega
    have hs := h k.val (n - k.val) hk s
    rw [map_smul] at hs
    rw [← Finset.smul_sum, ← smul_add, hs, smul_zero]

private theorem spatial_weight (m : ℕ) (c : ℂ) (d : Data (m + 1)) (i : Fin 4) :
    (∑ s : Sym (Fin 4) m, z.2 i • (c * ((s : Multiset (Fin 4)).map z.2).prod) •
      ((s : Multiset (Fin 4)).count i + 1 : ℂ) • d (s.cons i)) =
    ∑ s : Sym (Fin 4) (m + 1), ((s : Multiset (Fin 4)).count i : ℂ) •
      (c * ((s : Multiset (Fin 4)).map z.2).prod) • d s := by
  symm
  rw [← Finset.sum_filter_of_ne (p := fun s ↦ i ∈ s)]
  · symm
    refine Finset.sum_bij (fun s _ ↦ s.cons i) (by simp) ?_ ?_ ?_
    · intro s _ t _ h
      exact (Sym.cons_inj_right i s t).mp h
    · intro s h
      have hi := (Finset.mem_filter.mp h).2
      exact ⟨s.erase i hi, Finset.mem_univ _, Sym.cons_erase hi⟩
    · intro s _
      simp only [Sym.coe_cons, Multiset.count_cons_self, Nat.cast_add, Nat.cast_one,
        Multiset.map_cons, Multiset.prod_cons, smul_smul]
      congr 1
      ring
  · intro s _ h
    by_contra hi
    exact h (by simp [Multiset.count_eq_zero_of_notMem (show i ∉ (s : Multiset _) from hi)])

private theorem spatial_euler (m : ℕ) (c : ℂ) (d : Data (m + 1)) :
    (∑ i, ∑ s : Sym (Fin 4) m, z.2 i • (c * ((s : Multiset (Fin 4)).map z.2).prod) •
      ((s : Multiset (Fin 4)).count i + 1 : ℂ) • d (s.cons i)) =
    ∑ s : Sym (Fin 4) (m + 1), (m + 1 : ℂ) •
      (c * ((s : Multiset (Fin 4)).map z.2).prod) • d s := by
  simp_rw [spatial_weight]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [← Finset.sum_smul, ← Nat.cast_sum]
    simp

private def weighted (u : Layers n) (k m : ℕ) (h : k + m = n) (a : ℂ) : Spinor :=
  ∑ s : Sym (Fin 4) m, (z.1 ^ k * ((s : Multiset (Fin 4)).map z.2).prod) •
    a • u k m ⟨h⟩ s

private theorem weighted_eq (u : Layers n) (k m r : ℕ) (h : k + m = n) (g : k + r = n)
    (a : ℂ) : weighted n z u k m h a = weighted n z u k r g a := by
  have hm : m = r := by omega
  subst r
  rfl

private theorem normal_euler (u : Layers (n + 1)) :
    z.1 • eval n (dtCoeffs n u) z.1 z.2 =
      eval (n + 1) (fun k m h s ↦ (k : ℂ) • u k m h s) z.1 z.2 := by
  unfold eval
  rw [Fin.sum_univ_succ (n := n + 1)]
  simp only [Fin.val_zero, Nat.cast_zero, zero_smul, smul_zero, Finset.sum_const_zero, zero_add,
    Finset.smul_sum, Fin.val_succ, Nat.cast_add, Nat.cast_one, dtCoeffs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Eq.trans ?_ (weighted_eq (n + 1) z u (k.val + 1) (n - k.val)
    (n + 1 - (k.val + 1)) (by omega) (by omega) (k.val + 1))
  unfold weighted
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [pow_succ, smul_smul]
  congr 1
  ring

private theorem tangent_euler (u : Layers (n + 1)) :
    (∑ i, z.2 i • eval n (dxCoeffs n u i) z.1 z.2) =
      eval (n + 1) (fun k m h s ↦ (m : ℂ) • u k m h s) z.1 z.2 := by
  unfold eval
  rw [Fin.sum_univ_castSucc (n := n + 1)]
  simp only [Fin.val_last, Nat.sub_self, Nat.cast_zero, zero_smul, smul_zero,
    Finset.sum_const_zero, add_zero, Finset.smul_sum, Fin.val_castSucc, dxCoeffs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h : n + 1 - k.val = (n - k.val) + 1 := by omega
  rw [spatial_euler z (n - k.val) (z.1 ^ k.val) (u k.val (n - k.val + 1) ⟨by omega⟩)]
  refine Eq.trans ?_ (weighted_eq (n + 1) z u k.val (n - k.val + 1)
    (n + 1 - k.val) (by omega) (by omega) ↑(n + 1 - k.val))
  unfold weighted
  rw [h]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [Nat.cast_add, Nat.cast_one, smul_comm]

/-- The Euler equation follows from total degree, without a monogenicity assumption. -/
theorem polynomialJet_euler (u : Layers n) :
    (polynomialJet z n u).euler z = (n : ℂ) • eval n u z.1 z.2 := by
  cases n with
  | zero => simp [polynomialJet, Jet.euler]
  | succ n =>
    simp only [Jet.euler, polynomialJet, normal_euler, tangent_euler]
    unfold eval
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h : ((k.val + (n + 1 - k.val) : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by
      rw [Nat.add_sub_of_le (by omega)]
    rw [← smul_add, ← add_smul, ← Nat.cast_add, h, smul_comm]

/-- For the actual tower with the Clifford recurrence, the two angular equations at
every real point of the sphere require no hypothesis about eigenvectors or multiplicities. -/
theorem angular_pair (u : solutions diracMatrices n) (p : UnitSphere) :
    (polynomialJet (coords p) n u.val).angular (coords p) =
      -((n : ℂ) + 2) • sphereRestriction diracMatrices n u p ∧
    ((polynomialJet (coords p) n u.val).radial (coords p)).angular (coords p) =
      ((n : ℂ) + 2) • radialRestriction diracMatrices n u p := by
  have h := Jet.angular_pair n (coords p) (polynomialJet (coords p) n u.val)
    (polynomialJet_flat n (coords p) u) (by rw [polynomialJet_euler, polynomialJet_value])
  rw [polynomialJet_value] at h
  exact h

end
end SKEFTHawking.PinPlusSpinorRestriction
