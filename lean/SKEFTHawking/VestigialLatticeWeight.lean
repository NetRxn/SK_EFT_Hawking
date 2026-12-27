import Mathlib

/-!
# Exact symmetries of the lattice weight for composite tetrads

The lattice model has a real auxiliary field `h (x, μ, a)` on the link from the site `x` to its
neighbour `s x μ`, and an antisymmetric fermion matrix `A` that is linear in `h`. Its weight is
`exp (-∑ h² / (4 g)) * det (Aᵀ * A + m²) ^ (1 / 4)` (`latticeWeight`). There is no hopping term
without `h`. Two exact statements restrict what a simulation can show.

* The sign of the fermions at one site can be absorbed in `h`
  (`latticeWeight_siteSignInvariant`). The mean of `h` is then zero at every coupling, mass and
  volume (`mean_link_eq_zero`), links in one direction are uncorrelated
  (`correlation_eq_zero`), and the square of the lattice sum of `h` has the value of independent
  links (`tetrad_signal_eq`). Off-diagonal metric components and products over all directions
  have zero mean (`mean_metric_offDiag_eq_zero`, `mean_prod_eq_zero`). Diagonal metric components
  are invariant, so this symmetry does not restrict them.
* The coupling can be absorbed in `h` and `m` (`weightedMean_eq`). At `m = 0` every Binder ratio is
  independent of `g` (`lattice_binder_independent`). At `m ≠ 0` it depends on `g` and `m` only
  through `m / √g` (`lattice_binder_eq`).

Scope: finite lattices in which no site is its own neighbour. Infinite volume is not treated. The
correlation statements also need that two steps in one direction do not return to the start, which
excludes a side of length two. The off-diagonal and product statements need distinct neighbours in
different directions. An expectation is a Lean integral, which is zero when the function is not
integrable.
-/

noncomputable section

namespace SKEFTHawking.VestigialLatticeWeight

open MeasureTheory Matrix

section SiteSigns

variable {X : Type*} [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]

/-- The sign change of the auxiliary field at the single site `z`: the component on the link from
`x` to `s x μ` changes sign once for each end of the link that is `z`. -/
def siteFlip (s : X → ι → X) (z : X) (h : X × ι × κ → ℝ) : X × ι × κ → ℝ := fun i =>
  ((if i.1 = z then -1 else 1) * (if s i.1 i.2.1 = z then -1 else 1)) * h i

/-- The weight does not change when the sign of the fermions at one site is absorbed in `h`. -/
def SiteSignInvariant (s : X → ι → X) (w : (X × ι × κ → ℝ) → ℝ) : Prop :=
  ∀ z h, w (siteFlip s z h) = w h

theorem measurePreserving_siteFlip (s : X → ι → X) (z : X) :
    MeasurePreserving (siteFlip (κ := κ) s z) := by
  have h1 : ∀ i : X × ι × κ, MeasurePreserving
      (fun t : ℝ => ((if i.1 = z then -1 else 1) * (if s i.1 i.2.1 = z then -1 else 1)) * t) := by
    intro i
    split_ifs <;> simp only [mul_one, one_mul, mul_neg, neg_mul, neg_neg]
    · exact MeasurePreserving.id _
    · exact Measure.measurePreserving_neg _
    · exact Measure.measurePreserving_neg _
    · exact MeasurePreserving.id _
  exact volume_preserving_pi h1

/-- An observable that changes sign under the flip at one site has zero mean. -/
theorem integral_eq_zero_of_odd (s : X → ι → X) {w : (X × ι × κ → ℝ) → ℝ}
    (hw : SiteSignInvariant s w) (z : X) {f : (X × ι × κ → ℝ) → ℝ}
    (hf : ∀ h, f (siteFlip s z h) = -f h) : ∫ h, w h * f h = 0 := by
  have hemb : MeasurableEmbedding (siteFlip (κ := κ) s z) := by
    have hinv : Function.Involutive (siteFlip (κ := κ) s z) := by
      intro h
      funext i
      simp only [siteFlip]
      split_ifs <;> ring
    exact (MeasurableEquiv.ofInvolutive _ hinv
      (measurePreserving_siteFlip s z).measurable).measurableEmbedding
  have h1 := (measurePreserving_siteFlip (κ := κ) s z).integral_comp hemb fun h => w h * f h
  simp only [hw z, hf, mul_neg, integral_neg] at h1
  linarith

/-- **The lattice tetrad has zero mean** for every weight with the site sign symmetry. The field on
the link from `x` to `s x μ` changes sign with the fermions at `x`. -/
theorem mean_link_eq_zero (s : X → ι → X) (hs : ∀ x μ, s x μ ≠ x) {w : (X × ι × κ → ℝ) → ℝ}
    (hw : SiteSignInvariant s w) (x : X) (μ : ι) (a : κ) : ∫ h, w h * h (x, μ, a) = 0 :=
  integral_eq_zero_of_odd s hw x fun h => by simp [siteFlip, hs]

/-- **Tetrads on different links in one direction are uncorrelated.** -/
theorem correlation_eq_zero (s : X → ι → X) (hs : ∀ x μ, s x μ ≠ x)
    (hs2 : ∀ x μ, s (s x μ) μ ≠ x) {w : (X × ι × κ → ℝ) → ℝ}
    (hw : SiteSignInvariant s w) {x y : X} (hxy : x ≠ y) (μ : ι) (a b : κ) :
    ∫ h, w h * (h (x, μ, a) * h (y, μ, b)) = 0 := by
  by_cases hy : s y μ = x
  · have hx : s x μ ≠ y := fun h => hs2 y μ (by rw [hy, h])
    exact integral_eq_zero_of_odd s hw y fun h => by simp [siteFlip, hs, hx, hxy]
  · exact integral_eq_zero_of_odd s hw x fun h => by simp [siteFlip, hs, hy, hxy.symm]

/-- **The tetrad signal is the sum of its local values.** If the second moments are integrable, the
mean square of the lattice sum equals the sum of the mean squares, as for uncorrelated links of zero
mean. -/
theorem tetrad_signal_eq (s : X → ι → X) (hs : ∀ x μ, s x μ ≠ x)
    (hs2 : ∀ x μ, s (s x μ) μ ≠ x) {w : (X × ι × κ → ℝ) → ℝ} (hw : SiteSignInvariant s w)
    (μ : ι) (a : κ)
    (hi : ∀ x y : X, Integrable fun h : X × ι × κ → ℝ => w h * (h (x, μ, a) * h (y, μ, a))) :
    ∫ h, w h * (∑ x, h (x, μ, a)) ^ 2 = ∑ x, ∫ h, w h * h (x, μ, a) ^ 2 := by
  have h1 : ∀ h : X × ι × κ → ℝ, w h * (∑ x, h (x, μ, a)) ^ 2
      = ∑ x, ∑ y, w h * (h (x, μ, a) * h (y, μ, a)) := by
    intro h
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
  simp only [h1]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y, Finset.sum_eq_single x]
  · simp only [sq]
  · intro y _ hyx
    exact correlation_eq_zero s hs hs2 hw hyx.symm μ a a
  · simp

/-- **Off-diagonal metric components have zero mean** when the two directions lead to different
neighbours. -/
theorem mean_metric_offDiag_eq_zero (s : X → ι → X) (hs : ∀ x μ, s x μ ≠ x)
    {w : (X × ι × κ → ℝ) → ℝ} (hw : SiteSignInvariant s w) (x : X) {μ ν : ι}
    (hμν : s x μ ≠ s x ν) (a : κ) : ∫ h, w h * (h (x, μ, a) * h (x, ν, a)) = 0 :=
  integral_eq_zero_of_odd s hw (s x μ) fun h => by
    simp [siteFlip, (hs x μ).symm, hμν.symm]

/-- The product at one site of tetrad components over all directions, of which the determinant is a
signed sum, has zero mean when the neighbours of `x` are distinct. -/
theorem mean_prod_eq_zero (s : X → ι → X) (hs : ∀ x μ, s x μ ≠ x)
    {w : (X × ι × κ → ℝ) → ℝ} (hw : SiteSignInvariant s w) (x : X)
    (hinj : Function.Injective (s x)) (μ₀ : ι) (c : ι → κ) :
    ∫ h, w h * ∏ μ, h (x, μ, c μ) = 0 := by
  classical
  refine integral_eq_zero_of_odd s hw (s x μ₀) fun h => ?_
  simp only [siteFlip, (hs x μ₀).symm, ite_false, one_mul, hinj.eq_iff, Finset.prod_mul_distrib,
    Finset.prod_ite_eq', Finset.mem_univ, ite_true, neg_mul]

end SiteSigns

section HoppingWeight

variable {X : Type*} [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]
  {S : Type*} [Fintype S] [DecidableEq S]

/-- The forward half of the fermion matrix: the block from `x` to its neighbour `s x μ` is
`∑ a, h (x, μ, a) • C x μ a`. The matrices `C` contain the gamma matrices and the gauge links. -/
def forwardHop (s : X → ι → X) (C : X → ι → κ → Matrix S S ℝ) (h : X × ι × κ → ℝ) :
    Matrix (X × S) (X × S) ℝ := fun p q =>
  ∑ μ, ∑ a, if s p.1 μ = q.1 then h (p.1, μ, a) * C p.1 μ a p.2 q.2 else 0

/-- The antisymmetric fermion matrix of the lattice code. -/
def hopMatrix (s : X → ι → X) (C : X → ι → κ → Matrix S S ℝ) (h : X × ι × κ → ℝ) :
    Matrix (X × S) (X × S) ℝ := forwardHop s C h - (forwardHop s C h)ᵀ

/-- The sign of the fermions at the site `z`, as a diagonal matrix. -/
def siteSign (z : X) : Matrix (X × S) (X × S) ℝ :=
  Matrix.diagonal fun p => if p.1 = z then -1 else 1

theorem siteSign_mul_self (z : X) : (siteSign z : Matrix (X × S) (X × S) ℝ) * siteSign z = 1 := by
  rw [siteSign, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext p
  split_ifs <;> norm_num

theorem hopMatrix_siteFlip (s : X → ι → X) (C : X → ι → κ → Matrix S S ℝ) (z : X)
    (h : X × ι × κ → ℝ) :
    hopMatrix s C (siteFlip s z h) = siteSign z * hopMatrix s C h * siteSign z := by
  have h1 : forwardHop s C (siteFlip s z h) = siteSign z * forwardHop s C h * siteSign z := by
    ext p q
    rw [siteSign, Matrix.mul_diagonal, Matrix.diagonal_mul, forwardHop, forwardHop,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hq : s p.1 μ = q.1
    · simp only [hq, ite_true, siteFlip]
      ring
    · simp [hq]
  have h2 : (siteSign z : Matrix (X × S) (X × S) ℝ)ᵀ = siteSign z := Matrix.diagonal_transpose _
  rw [hopMatrix, h1, Matrix.transpose_mul, Matrix.transpose_mul, h2, hopMatrix, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_assoc _ _ᵀ]

/-- The intended weight of the lattice simulations at coupling `g` and mass `m`, for fixed links. -/
def latticeWeight (s : X → ι → X) (C : X → ι → κ → Matrix S S ℝ) (g m : ℝ)
    (h : X × ι × κ → ℝ) : ℝ :=
  Real.exp (-(∑ i, h i ^ 2) / (4 * g)) *
    ((hopMatrix s C h)ᵀ * hopMatrix s C h
      + m ^ 2 • (1 : Matrix (X × S) (X × S) ℝ)).det ^ (1 / 4 : ℝ)

/-- **The lattice weight has the site sign symmetry**, for every coupling, mass and link
configuration. -/
theorem latticeWeight_siteSignInvariant (s : X → ι → X) (C : X → ι → κ → Matrix S S ℝ) (g m : ℝ) :
    SiteSignInvariant s (latticeWeight s C g m) := by
  intro z h
  have hsq : ∀ i, siteFlip s z h i ^ 2 = h i ^ 2 := by
    intro i
    simp only [siteFlip]
    split_ifs <;> ring
  have h2 : (siteSign z : Matrix (X × S) (X × S) ℝ)ᵀ = siteSign z := Matrix.diagonal_transpose _
  have hdd := siteSign_mul_self (X := X) (S := S) z
  have hM : (hopMatrix s C (siteFlip s z h))ᵀ * hopMatrix s C (siteFlip s z h)
        + m ^ 2 • (1 : Matrix (X × S) (X × S) ℝ)
      = siteSign z * ((hopMatrix s C h)ᵀ * hopMatrix s C h
        + m ^ 2 • (1 : Matrix (X × S) (X × S) ℝ)) * siteSign z := by
    rw [hopMatrix_siteFlip, Matrix.transpose_mul, Matrix.transpose_mul, h2, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hdd]
    congr 1
    calc siteSign z * ((hopMatrix s C h)ᵀ * siteSign z)
          * (siteSign z * hopMatrix s C h * siteSign z)
        = siteSign z * (hopMatrix s C h)ᵀ * (siteSign z * siteSign z) * hopMatrix s C h
          * siteSign z := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hdd, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hdet : (siteSign z : Matrix (X × S) (X × S) ℝ).det *
      (siteSign z : Matrix (X × S) (X × S) ℝ).det = 1 := by
    rw [← Matrix.det_mul, hdd, Matrix.det_one]
  rw [latticeWeight, latticeWeight, hM, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdet,
    one_mul]
  simp only [hsq]

end HoppingWeight

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
variable {Y : Type*} [MeasurableSpace Y]

/-- The unnormalized mean of `f` at coupling `g` and mass `m`: the weight `exp (-Q h / (4 g))` of
the auxiliary field `h`, times a fermion factor `P h m y`, integrated over `h` and the gauge links
`y`. -/
def weightedSum (ν : Measure Y) (Q : E → ℝ) (P : E → ℝ → Y → ℝ) (g m : ℝ) (f : E → ℝ) : ℝ :=
  ∫ y, (∫ h, Real.exp (-Q h / (4 * g)) * P h m y * f h) ∂ν

/-- The mean of `f` at coupling `g` and mass `m`. -/
def weightedMean (ν : Measure Y) (Q : E → ℝ) (P : E → ℝ → Y → ℝ) (g m : ℝ) (f : E → ℝ) : ℝ :=
  weightedSum ν Q P g m f / weightedSum ν Q P g m 1

/-- The auxiliary field action scales as a quadratic form. -/
def QuadraticScaling (Q : E → ℝ) : Prop := ∀ c : ℝ, 0 < c → ∀ h, Q (c • h) = c ^ 2 * Q h

/-- The fermion factor is homogeneous of degree `k` in the field and the mass together. -/
def JointlyHomogeneous (P : E → ℝ → Y → ℝ) (k : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ h m y, P (c • h) (c * m) y = c ^ k * P h m y

theorem weightedSum_eq (ν : Measure Y) {Q : E → ℝ} (hQ : QuadraticScaling Q)
    (P : E → ℝ → Y → ℝ) {k : ℕ}
    (hP : JointlyHomogeneous P k) {g : ℝ} (hg : 0 < g) (m : ℝ) (f : E → ℝ) :
    weightedSum ν Q P g m f
      = √g ^ (Module.finrank ℝ E + k) * weightedSum ν Q P 1 (m / √g) fun h => f (√g • h) := by
  have hs : 0 < √g := Real.sqrt_pos.2 hg
  have key : ∀ y, ∫ h, Real.exp (-Q h / (4 * g)) * P h m y * f h
      = √g ^ (Module.finrank ℝ E + k) *
        ∫ h, Real.exp (-Q h / (4 * 1)) * P h (m / √g) y * f (√g • h) := by
    intro y
    have hc := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
      (fun h => Real.exp (-Q h / (4 * g)) * P h m y * f h) √g (hR := hs.le)
    have hpt : ∀ h : E, Real.exp (-Q (√g • h) / (4 * g)) * P (√g • h) m y * f (√g • h)
        = √g ^ k * (Real.exp (-Q h / (4 * 1)) * P h (m / √g) y * f (√g • h)) := by
      intro h
      have h1 : -Q (√g • h) / (4 * g) = -Q h / (4 * 1) := by
        rw [hQ _ hs, Real.sq_sqrt hg.le]
        field_simp
      have h2 := hP √g hs h (m / √g) y
      rw [mul_div_cancel₀ m hs.ne'] at h2
      rw [h1, h2]
      ring
    simp only [hpt, integral_const_mul, smul_eq_mul] at hc
    rw [pow_add, mul_assoc, hc, ← mul_assoc, mul_inv_cancel₀ (pow_pos hs _).ne', one_mul]
  simp only [weightedSum, key, integral_const_mul]

/-- **The coupling only rescales the field.** With a jointly homogeneous fermion factor, the mean of
`f` at coupling `g` and mass `m` is the mean of `f (√g • h)` at coupling one and mass `m / √g`. -/
theorem weightedMean_eq (ν : Measure Y) {Q : E → ℝ} (hQ : QuadraticScaling Q)
    (P : E → ℝ → Y → ℝ) {k : ℕ}
    (hP : JointlyHomogeneous P k) {g : ℝ} (hg : 0 < g) (m : ℝ) (f : E → ℝ) :
    weightedMean ν Q P g m f = weightedMean ν Q P 1 (m / √g) fun h => f (√g • h) := by
  have hs : 0 < √g := Real.sqrt_pos.2 hg
  rw [weightedMean, weightedSum_eq ν hQ P hP hg, weightedSum_eq ν hQ P hP hg, weightedMean]
  exact mul_div_mul_left _ _ (pow_pos hs _).ne'

/-- **Without a mass, the mean of a scale invariant observable does not depend on the coupling.** -/
theorem massless_mean_independent (ν : Measure Y) {Q : E → ℝ} (hQ : QuadraticScaling Q)
    (P : E → ℝ → Y → ℝ) {k : ℕ}
    (hP : JointlyHomogeneous P k) {g₁ g₂ : ℝ} (h₁ : 0 < g₁) (h₂ : 0 < g₂) (f : E → ℝ)
    (hf : ∀ c : ℝ, 0 < c → ∀ h, f (c • h) = f h) :
    weightedMean ν Q P g₁ 0 f = weightedMean ν Q P g₂ 0 f := by
  rw [weightedMean_eq ν hQ P hP h₁, weightedMean_eq ν hQ P hP h₂]
  simp [hf _ (Real.sqrt_pos.2 h₁), hf _ (Real.sqrt_pos.2 h₂)]

/-- **The Binder ratio `⟨q⁴⟩ / ⟨q²⟩²` depends on the coupling and the mass only through `m / √g`**,
for an order parameter `q` of any degree `p` in the field. -/
theorem binder_eq (ν : Measure Y) {Q : E → ℝ} (hQ : QuadraticScaling Q)
    (P : E → ℝ → Y → ℝ) {k p : ℕ} (hP : JointlyHomogeneous P k) {g : ℝ} (hg : 0 < g) (m : ℝ)
    (q : E → ℝ) (hq : ∀ c : ℝ, 0 < c → ∀ h, q (c • h) = c ^ p * q h) :
    weightedMean ν Q P g m (fun h => q h ^ 4) / weightedMean ν Q P g m (fun h => q h ^ 2) ^ 2
      = weightedMean ν Q P 1 (m / √g) (fun h => q h ^ 4)
        / weightedMean ν Q P 1 (m / √g) (fun h => q h ^ 2) ^ 2 := by
  have hs : 0 < √g := Real.sqrt_pos.2 hg
  have hpow : ∀ j : ℕ, weightedMean ν Q P g m (fun h => q h ^ j)
      = √g ^ (p * j) * weightedMean ν Q P 1 (m / √g) fun h => q h ^ j := by
    intro j
    rw [weightedMean_eq ν hQ P hP hg]
    simp only [hq _ hs, mul_pow, ← pow_mul]
    simp only [weightedMean, weightedSum]
    rw [← mul_div_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    dsimp only
    ring
  rw [hpow 4, hpow 2, mul_pow, ← pow_mul]
  have : p * 4 = p * 2 * 2 := by ring
  rw [this]
  exact mul_div_mul_left _ _ (pow_pos hs _).ne'

end Scaling

section LatticeScaling

variable {X : Type*} [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]
  {S : Type*} [Fintype S] [DecidableEq S]

omit [Fintype X] [Fintype S] [DecidableEq S] in
theorem hopMatrix_smul (s : X → ι → X) (C : X → ι → κ → Matrix S S ℝ) (c : ℝ)
    (h : X × ι × κ → ℝ) : hopMatrix s C (c • h) = c • hopMatrix s C h := by
  have h1 : forwardHop s C (c • h) = c • forwardHop s C h := by
    ext p q
    simp only [forwardHop, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum, mul_ite,
      mul_zero, mul_assoc]
  rw [hopMatrix, h1, Matrix.transpose_smul, ← smul_sub, hopMatrix]

/-- The fermion factor of the lattice weight. At `m = 0` it is `√|det A|`, the absolute Pfaffian of
the antisymmetric matrix `A`. -/
def fermionFactor (s : X → ι → X) (h : X × ι × κ → ℝ) (m : ℝ)
    (C : X → ι → κ → Matrix S S ℝ) : ℝ :=
  ((hopMatrix s C h)ᵀ * hopMatrix s C h + m ^ 2 • (1 : Matrix (X × S) (X × S) ℝ)).det ^ (1 / 4 : ℝ)

/-- **The fermion factor is jointly homogeneous.** If the fermion matrix has `2 k` rows, the degree
is `k`. -/
theorem fermionFactor_homogeneous (s : X → ι → X) {k : ℕ} (hk : Fintype.card (X × S) = 2 * k) :
    JointlyHomogeneous (fermionFactor (κ := κ) (S := S) s) k := by
  intro c hc h m C
  have hmat : (hopMatrix s C (c • h))ᵀ * hopMatrix s C (c • h)
        + (c * m) ^ 2 • (1 : Matrix (X × S) (X × S) ℝ)
      = c ^ 2 • ((hopMatrix s C h)ᵀ * hopMatrix s C h
        + m ^ 2 • (1 : Matrix (X × S) (X × S) ℝ)) := by
    simp only [hopMatrix_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      smul_add]
    ring_nf
  have hpos : 0 ≤ ((hopMatrix s C h)ᵀ * hopMatrix s C h
      + m ^ 2 • (1 : Matrix (X × S) (X × S) ℝ)).det := by
    refine Matrix.PosSemidef.det_nonneg (Matrix.PosSemidef.add ?_ ?_)
    · simpa using Matrix.posSemidef_conjTranspose_mul_self (hopMatrix s C h)
    · exact Matrix.PosSemidef.one.smul (sq_nonneg m)
  rw [fermionFactor, fermionFactor, hmat, Matrix.det_smul, hk,
    Real.mul_rpow (by positivity) hpos, ← pow_mul, ← Real.rpow_natCast c, ← Real.rpow_mul hc.le,
    ← Real.rpow_natCast c]
  congr 2
  push_cast
  ring

/-- **The Binder ratios of the lattice weight depend on the coupling and the mass only through
`m / √g`**, for any distribution `ν` of the gauge links that does not depend on `g`. -/
theorem lattice_binder_eq (s : X → ι → X)
    [MeasurableSpace (X → ι → κ → Matrix S S ℝ)] (ν : Measure (X → ι → κ → Matrix S S ℝ))
    {k p : ℕ} (hk : Fintype.card (X × S) = 2 * k) {g : ℝ} (hg : 0 < g) (m : ℝ)
    (q : (X × ι × κ → ℝ) → ℝ) (hq : ∀ c : ℝ, 0 < c → ∀ h, q (c • h) = c ^ p * q h) :
    weightedMean ν (fun h => ∑ i, h i ^ 2) (fermionFactor s) g m (fun h => q h ^ 4)
        / weightedMean ν (fun h => ∑ i, h i ^ 2) (fermionFactor s) g m (fun h => q h ^ 2) ^ 2
      = weightedMean ν (fun h => ∑ i, h i ^ 2) (fermionFactor s) 1 (m / √g) (fun h => q h ^ 4)
        / weightedMean ν (fun h => ∑ i, h i ^ 2) (fermionFactor s) 1 (m / √g)
          (fun h => q h ^ 2) ^ 2 := by
  refine binder_eq ν ?_ _ (fermionFactor_homogeneous s hk) hg m q hq
  intro c _ h
  simp [mul_pow, Finset.mul_sum]

/-- **The lattice weight at `m = 0` has Binder ratios that do not depend on the coupling**, for any
distribution `ν` of the gauge links that does not depend on `g`. By `weightedMean_eq`, the states at
two couplings are then dilations of each other. -/
theorem lattice_binder_independent (s : X → ι → X)
    [MeasurableSpace (X → ι → κ → Matrix S S ℝ)] (ν : Measure (X → ι → κ → Matrix S S ℝ))
    {k p : ℕ} (hk : Fintype.card (X × S) = 2 * k) {g : ℝ} (hg : 0 < g)
    (q : (X × ι × κ → ℝ) → ℝ) (hq : ∀ c : ℝ, 0 < c → ∀ h, q (c • h) = c ^ p * q h) :
    weightedMean ν (fun h => ∑ i, h i ^ 2) (fermionFactor s) g 0 (fun h => q h ^ 4)
        / weightedMean ν (fun h => ∑ i, h i ^ 2) (fermionFactor s) g 0 (fun h => q h ^ 2) ^ 2
      = weightedMean ν (fun h => ∑ i, h i ^ 2) (fermionFactor s) 1 0 (fun h => q h ^ 4)
        / weightedMean ν (fun h => ∑ i, h i ^ 2) (fermionFactor s) 1 0 (fun h => q h ^ 2) ^ 2 := by
  simpa using lattice_binder_eq s ν hk hg 0 q hq

end LatticeScaling

end SKEFTHawking.VestigialLatticeWeight
