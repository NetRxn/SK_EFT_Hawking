import Mathlib

/-!
# The lattice fermion weight does not change sign

On a lattice of even extent the fermion matrix of the tetrad lattice model joins even sites to odd
sites. It has the form `A = [[0, B], [-Bᵀ, 0]]`, so `det A = (det B)²`. The Pfaffian of `A`
equals `det B`, because `B` has `4 V` rows and the number of sites `V` is even. This module proves
`0 ≤ det B`.

The proof uses two facts. A real matrix that commutes with a complex structure has determinant
`|det_ℂ|²`, which is not negative (`det_nonneg_of_commute`). Each block of `B` has the form
`J₁ C`, where `J₁² = J₂² = -1`, `J₁` and `J₂` anticommute, and `C` commutes with `J₂`.

* `hopping_det_nonneg`: the general statement for blocks that anticommute with `J`.
* `tetrad_det_nonneg`: the statement for blocks `J₁ C` in the 8 × 8 real representation. Any link
  that commutes with `J₂` may be part of `C`. Spin rotations do, because `J₂` commutes with each
  gamma matrix (`J2Z_gammaZ`); that step is not formalized.
* `frozen_tetrad_det_nonneg`: the statement for links equal to one and any real field `h`.

The matrices `gammaZ`, `J1Z` and `J2Z` are those of the simulation code, and the relations between
them are checked entry by entry. The Pfaffian itself is not defined here. A related argument is in
Wei, Wu, Li, Zhang and Xiang, Phys. Rev. Lett. 116, 250601 (2016).
-/

noncomputable section
namespace SKEFTHawking.LatticeWeightSign
open Matrix

/-- Real vectors with multiplication by `i` given by a matrix `J` with `J² = -1`. -/
def JVec {N : Type*} (_J : Matrix N N ℝ) := N → ℝ

variable {N : Type*} [Fintype N] [DecidableEq N]

instance (J : Matrix N N ℝ) : AddCommGroup (JVec J) := inferInstanceAs (AddCommGroup (N → ℝ))
instance (J : Matrix N N ℝ) : Module ℝ (JVec J) := inferInstanceAs (Module ℝ (N → ℝ))
instance (J : Matrix N N ℝ) : FiniteDimensional ℝ (JVec J) :=
  inferInstanceAs (FiniteDimensional ℝ (N → ℝ))

/-- The matrix `B` as a real linear map. -/
def act (J B : Matrix N N ℝ) : JVec J →ₗ[ℝ] JVec J := Matrix.toLin' B

theorem act_mul (J A B : Matrix N N ℝ) (v : JVec J) : act J (A * B) v = act J A (act J B v) := by
  simp only [act, Matrix.toLin'_mul]
  rfl

theorem act_sq (J : Matrix N N ℝ) (hJ : J * J = -1) :
    (act J J : Module.End ℝ (JVec J)) * act J J = -1 := by
  ext1 v
  change act J J (act J J v) = -v
  rw [← act_mul, hJ]
  simp only [act, map_neg, Matrix.toLin'_one]
  rfl

/-- The complex structure given by `J`. -/
@[reducible] def complexModule (J : Matrix N N ℝ) (hJ : J * J = -1) : Module ℂ (JVec J) :=
  Module.compHom (JVec J)
    (Complex.liftAux (act J J : Module.End ℝ (JVec J)) (act_sq J hJ)).toRingHom

/-- **A real matrix that commutes with a complex structure has a non-negative determinant.** -/
theorem det_nonneg_of_commute (J B : Matrix N N ℝ) (hJ : J * J = -1) (h : B * J = J * B) :
    0 ≤ B.det := by
  let _ := complexModule J hJ
  have hsm : ∀ (z : ℂ) (v : JVec J), z • v = z.re • v + z.im • act J J v := by
    intro z v
    change (Complex.liftAux (act J J : Module.End ℝ (JVec J)) (act_sq J hJ) z) v = _
    rw [Complex.liftAux_apply]
    simp [Algebra.algebraMap_eq_smul_one]
  have : IsScalarTower ℝ ℂ (JVec J) := ⟨fun r z v => by
    rw [hsm, hsm]
    simp [mul_smul, smul_add]⟩
  let f : JVec J →ₗ[ℂ] JVec J :=
    { toFun := act J B
      map_add' := map_add _
      map_smul' := fun z v => by
        simp only [RingHom.id_apply]
        rw [hsm, hsm, map_add, map_smul, map_smul, ← act_mul, h, act_mul] }
  have h1 : LinearMap.det (f.restrictScalars ℝ) = B.det := by
    have : f.restrictScalars ℝ = act J B := by ext1 v; rfl
    rw [this]
    exact LinearMap.det_toLin' B
  rw [← h1, LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  exact Complex.normSq_nonneg _

/-- **The sign of a fermion determinant with two anticommuting structures.** If `J` anticommutes
with `B`, and a second structure `J'` anticommutes with `J`, then `det B` is not negative. -/
theorem det_nonneg_of_anticommute (J J' B : Matrix N N ℝ) (hJ : J * J = -1) (hJ' : J' * J' = -1)
    (hJJ : J * J' = -(J' * J)) (h : J * B = -(B * J)) : 0 ≤ B.det := by
  have h1 : 0 ≤ (B * J').det := det_nonneg_of_commute J (B * J') hJ (by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc J, h, Matrix.neg_mul, Matrix.mul_assoc B J J', hJJ,
      Matrix.mul_neg, neg_neg])
  have h2 : 0 ≤ J'.det := det_nonneg_of_commute J' J' hJ' rfl
  have h3 : J'.det * J'.det = (-1 : Matrix N N ℝ).det := by rw [← Matrix.det_mul, hJ']
  have h4 : J'.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero, Matrix.det_neg, Matrix.det_one, mul_one] at h3
    exact pow_ne_zero _ (by norm_num) h3.symm
  rw [Matrix.det_mul] at h1
  exact nonneg_of_mul_nonneg_left h1 (lt_of_le_of_ne h2 h4.symm)

/-- The matrix that acts as `J` on the internal index at every site. -/
def onSites (Y : Type*) [DecidableEq Y] {S : Type*} (J : Matrix S S ℝ) :
    Matrix (Y × S) (Y × S) ℝ := fun p q => if p.1 = q.1 then J p.2 q.2 else 0

section Sites

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {S : Type*} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
theorem onSites_mul_apply (J : Matrix S S ℝ) (B : Matrix (Y × S) (Y × S) ℝ) (p q : Y × S) :
    (onSites Y J * B) p q = ∑ k, J p.2 k * B (p.1, k) q := by
  simp [Matrix.mul_apply, onSites, Fintype.sum_prod_type, ite_mul]

omit [DecidableEq S] in
theorem mul_onSites_apply (J : Matrix S S ℝ) (B : Matrix (Y × S) (Y × S) ℝ) (p q : Y × S) :
    (B * onSites Y J) p q = ∑ k, B p (q.1, k) * J k q.2 := by
  simp [Matrix.mul_apply, onSites, Fintype.sum_prod_type, mul_ite]

omit [DecidableEq S] in
theorem onSites_mul_onSites (J J' : Matrix S S ℝ) :
    onSites Y J * onSites Y J' = onSites Y (J * J') := by
  ext p q
  rw [onSites_mul_apply]
  by_cases h : p.1 = q.1 <;> simp [onSites, h, Matrix.mul_apply]

omit [Fintype Y] [Fintype S] [DecidableEq S] in
theorem onSites_neg (J : Matrix S S ℝ) : onSites Y (-J) = -onSites Y J := by
  ext p q
  by_cases h : p.1 = q.1 <;> simp [onSites, h]

omit [Fintype Y] [Fintype S] in
theorem onSites_one : onSites Y (1 : Matrix S S ℝ) = 1 := by
  ext p q
  by_cases h : p.1 = q.1 <;> simp [onSites, h, Matrix.one_apply, Prod.ext_iff]

/-- **The determinant of a hopping matrix between two sublattices is not negative** if each of its
blocks anticommutes with `J`, where `J² = J'² = -1` and `J` anticommutes with `J'`. The blocks may
contain any real coefficients and any links that commute with `J`. -/
theorem hopping_det_nonneg (J J' : Matrix S S ℝ) (hJ : J * J = -1) (hJ' : J' * J' = -1)
    (hJJ : J * J' = -(J' * J)) (B : Matrix (Y × S) (Y × S) ℝ)
    (hB : ∀ y y', J * (Matrix.of fun i j => B (y, i) (y', j))
      = -((Matrix.of fun i j => B (y, i) (y', j)) * J)) : 0 ≤ B.det := by
  refine det_nonneg_of_anticommute (onSites Y J) (onSites Y J') B ?_ ?_ ?_ ?_
  · rw [onSites_mul_onSites, hJ, onSites_neg, onSites_one]
  · rw [onSites_mul_onSites, hJ', onSites_neg, onSites_one]
  · rw [onSites_mul_onSites, onSites_mul_onSites, hJJ, onSites_neg]
  · ext p q
    rw [onSites_mul_apply, Matrix.neg_apply, mul_onSites_apply]
    have := congrFun (congrFun (hB p.1 q.1) p.2) q.2
    simpa [Matrix.mul_apply] using this

end Sites

/-! ### The 8 × 8 real matrices of the lattice model -/

/-- The matrix with entry `s i` in column `c i` of row `i` and zero elsewhere. -/
def signedPerm (c : Fin 8 → Fin 8) (s : Fin 8 → ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  fun i j => if j = c i then s i else 0

/-- The first complex structure. -/
def J1Z : Matrix (Fin 8) (Fin 8) ℤ :=
  signedPerm ![4, 5, 6, 7, 0, 1, 2, 3] ![-1, -1, 1, 1, 1, 1, -1, -1]

/-- The second complex structure. -/
def J2Z : Matrix (Fin 8) (Fin 8) ℤ :=
  signedPerm ![6, 7, 4, 5, 2, 3, 0, 1] ![-1, 1, -1, 1, 1, -1, 1, -1]

/-- The four real symmetric gamma matrices. -/
def gammaZ : Fin 4 → Matrix (Fin 8) (Fin 8) ℤ :=
  ![signedPerm ![7, 6, 5, 4, 3, 2, 1, 0] ![1, 1, 1, 1, 1, 1, 1, 1],
    signedPerm ![3, 2, 1, 0, 7, 6, 5, 4] ![1, 1, 1, 1, -1, -1, -1, -1],
    signedPerm ![1, 0, 3, 2, 5, 4, 7, 6] ![1, 1, -1, -1, 1, 1, -1, -1],
    signedPerm ![0, 1, 2, 3, 4, 5, 6, 7] ![1, -1, 1, -1, 1, -1, 1, -1]]

theorem J1Z_sq : J1Z * J1Z = -1 := by decide +kernel

theorem J2Z_sq : J2Z * J2Z = -1 := by decide +kernel

theorem J2Z_J1Z : J2Z * J1Z = -(J1Z * J2Z) := by decide +kernel

theorem J2Z_gammaZ (a : Fin 4) : J2Z * gammaZ a = gammaZ a * J2Z := by
  revert a; decide +kernel

/-- The gamma matrices satisfy the Clifford relations. -/
theorem gammaZ_clifford (a b : Fin 4) :
    gammaZ a * gammaZ b + gammaZ b * gammaZ a = if a = b then 2 else 0 := by
  revert a b; decide +kernel

/-- Each matrix `J₁ Γᵃ` is antisymmetric, so a backward hop has the same form as a forward hop
when the link is one. -/
theorem J1Z_gammaZ_transpose (a : Fin 4) : (J1Z * gammaZ a)ᵀ = -(J1Z * gammaZ a) := by
  revert a; decide +kernel

/-- An integer matrix as a real matrix. -/
abbrev toReal (M : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) ℝ :=
  M.map (Int.castRingHom ℝ)

theorem toReal_mul (M K : Matrix (Fin 8) (Fin 8) ℤ) :
    toReal (M * K) = toReal M * toReal K := Matrix.map_mul

theorem toReal_neg (M : Matrix (Fin 8) (Fin 8) ℤ) : toReal (-M) = -toReal M := by
  ext i j; simp [toReal]

theorem toReal_one : toReal 1 = 1 := Matrix.map_one _ (map_zero _) (map_one _)

/-- **The determinant of the even-to-odd block of the tetrad lattice model is not negative.** Each
block is `J₁ C` with a real matrix `C` that commutes with `J₂`. -/
theorem tetrad_det_nonneg {Y : Type*} [Fintype Y] [DecidableEq Y]
    (C : Y → Y → Matrix (Fin 8) (Fin 8) ℝ)
    (hC : ∀ y y', toReal J2Z * C y y' = C y y' * toReal J2Z)
    (B : Matrix (Y × Fin 8) (Y × Fin 8) ℝ)
    (hB : ∀ y y', (Matrix.of fun i j => B (y, i) (y', j)) = toReal J1Z * C y y') : 0 ≤ B.det := by
  have h1 : toReal J1Z * toReal J1Z = -1 := by rw [← toReal_mul, J1Z_sq, toReal_neg, toReal_one]
  have h2 : toReal J2Z * toReal J2Z = -1 := by rw [← toReal_mul, J2Z_sq, toReal_neg, toReal_one]
  have h3 : toReal J2Z * toReal J1Z = -(toReal J1Z * toReal J2Z) := by
    rw [← toReal_mul, J2Z_J1Z, toReal_neg, toReal_mul]
  refine hopping_det_nonneg (toReal J2Z) (toReal J1Z) h2 h1 h3 B fun y y' => ?_
  rw [hB, ← Matrix.mul_assoc, h3, Matrix.neg_mul, Matrix.mul_assoc, hC, Matrix.mul_assoc]

/-- **The same statement for links equal to one.** The field `h y y' a` is the sum of the fields on
the links from the even site `y` to the odd site `y'`, with either direction. -/
theorem frozen_tetrad_det_nonneg {Y : Type*} [Fintype Y] [DecidableEq Y]
    (h : Y → Y → Fin 4 → ℝ) (B : Matrix (Y × Fin 8) (Y × Fin 8) ℝ)
    (hB : ∀ y y', (Matrix.of fun i j => B (y, i) (y', j))
      = ∑ a, h y y' a • (toReal J1Z * toReal (gammaZ a))) : 0 ≤ B.det := by
  refine tetrad_det_nonneg (fun y y' => ∑ a, h y y' a • toReal (gammaZ a)) (fun y y' => ?_) B
    fun y y' => ?_
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← toReal_mul, J2Z_gammaZ, toReal_mul]
  · rw [hB, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun a _ => (Matrix.mul_smul _ _ _).symm

end SKEFTHawking.LatticeWeightSign
