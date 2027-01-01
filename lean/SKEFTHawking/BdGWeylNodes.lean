import SKEFTHawking.BdGHamiltonian

/-!
# Spectrum and gapless points of the lattice BdG Hamiltonian

The Hamiltonian `H_BdG r p₁ p₂ p₃` of `BdGHamiltonian.lean` has the transverse Wilson mass
`W = 2 - cos p₁ - cos p₂` with coefficient `r`, and the term
`h_tau p₃ = sin p₃ τ_z + (1 - cos p₃) τ_x`, whose square is `4 sin² (p₃ / 2)`. So its energies are
`± E₊` and `± E₋` with

`E_±² = sin² p₁ + sin² p₂ + (r W ± 2 sin (p₃ / 2))²`.

* `H_BdG_charpoly`, `H_BdG_charpoly_roots`: the characteristic polynomial and the four eigenvalues
  with multiplicity, for all real `r` and all momenta.
* `H_BdG_det_eq_zero_iff`: the zero energy condition.
* `gaplessSet_eq`: all gapless points of the Brillouin torus, as a function of `r`.
* `gaplessSet_eq_singleton_iff`: **the origin is the only gapless point exactly when `1 < |r|`.**
* `gaplessSet_of_abs_eq_one`: for `|r| = 1` there are two more, `(π, 0, π)` and `(0, π, π)`.
* `gaplessSet_zero`, `gaplessSet_ncard_of_lt_one`, `gaplessSet_ncard_of_eq_half`,
  `gaplessSet_ncard_of_lt_half`: the four points at `r = 0`, and the counts 5, 6, 7 for
  `1/2 < |r| < 1`, `|r| = 1/2`, `0 < |r| < 1/2`. The origin is included in all of them.
* `H_BdG_hasDerivAt_origin`, `weylVelocity_mul`: the linear term at the origin, and its handedness,
  which is minus the chiral charge `q_A 0`.
* `H_BdG_particleHole`: the particle-hole symmetry of the matrix.

## What "one Weyl point" means here

At the origin all four bands meet. The linear term is the sum of two Weyl terms of opposite
handedness, one for each value `± 1` of the chiral charge. As a plain `4 × 4` Bloch matrix this is
therefore a fourfold point whose two handednesses cancel. The particle-hole symmetry exchanges the
two terms, and a Nambu description counts each fermion twice, so the origin is one Weyl fermion of
the underlying theory. This last reading is an interpretation and not a theorem of this file.

## Credit and scope

The construction is due to L. Gioia and R. Thorngren (PRL 136, 061601). The BdG form and the
condition `|r| > 1` are in T. Misumi, arXiv:2512.22609. The papers were not rechecked here. The
statements below are derived from the definition of `H_BdG`. Free Hamiltonian only. No novelty is
claimed.
-/

set_option autoImplicit false

open Matrix Polynomial
open scoped Kronecker

noncomputable section

namespace SKEFTHawking.BdGWeylNodes

/-! ## The spectrum -/

/-- The mass of the `+` branch, `r W + 2 sin (p₃ / 2)`. It has period `4π` in `p₃`, and a shift by
`2π` gives the mass `r W - 2 sin (p₃ / 2)` of the `-` branch. -/
def branchMass (r p1 p2 p3 : ℝ) : ℝ := r * transverseWilson p1 p2 + 2 * Real.sin (p3 / 2)

/-- The energy `√(sin² p₁ + sin² p₂ + (r W + 2 sin (p₃ / 2))²)` of the `+` branch. It is the larger
of the two energies only where `r W sin (p₃ / 2) ≥ 0`. -/
def branchEnergy (r p1 p2 p3 : ℝ) : ℝ :=
  √(Real.sin p1 ^ 2 + Real.sin p2 ^ 2 + branchMass r p1 p2 p3 ^ 2)

/-- The shift of `p₃` by `2π` gives the mass of the other branch. -/
theorem branchMass_add_two_pi (r p1 p2 p3 : ℝ) :
    branchMass r p1 p2 (p3 + 2 * Real.pi) =
      r * transverseWilson p1 p2 - 2 * Real.sin (p3 / 2) := by
  rw [branchMass, show (p3 + 2 * Real.pi) / 2 = p3 / 2 + Real.pi by ring, Real.sin_add_pi]
  ring

theorem branchEnergy_sq (r p1 p2 p3 : ℝ) :
    branchEnergy r p1 p2 p3 ^ 2 =
      Real.sin p1 ^ 2 + Real.sin p2 ^ 2 + branchMass r p1 p2 p3 ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem four_mul_sin_half_sq (θ : ℝ) :
    4 * Real.sin (θ / 2) ^ 2 = 2 * (1 - Real.cos θ) := by
  have h := Real.cos_two_mul (θ / 2)
  rw [mul_div_cancel₀ θ two_ne_zero] at h
  linear_combination 4 * Real.sin_sq_add_cos_sq (θ / 2) + 2 * h

private theorem det_aux (a b m s c x : ℂ) :
    (!![x - b, 0, -(a - Complex.I * (m + s)), Complex.I * c;
        0, x - b, Complex.I * c, -(a - Complex.I * (m - s));
        -(a + Complex.I * (m + s)), -(Complex.I * c), x + b, 0;
        -(Complex.I * c), -(a + Complex.I * (m - s)), 0, x + b] : Matrix (Fin 4) (Fin 4) ℂ).det =
      (x ^ 2 - a ^ 2 - b ^ 2 - m ^ 2 - (s ^ 2 + c ^ 2)) ^ 2 - 4 * m ^ 2 * (s ^ 2 + c ^ 2) := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring_nf
  simp only [hI, hI4]
  ring

/-- **The characteristic determinant** of `H_BdG`. -/
theorem H_BdG_det_sub (r p1 p2 p3 : ℝ) (x : ℂ) :
    (Matrix.scalar BdGIndex x - H_BdG r p1 p2 p3).det =
      (x ^ 2 - (branchEnergy r p1 p2 p3 : ℂ) ^ 2) *
        (x ^ 2 - (branchEnergy r p1 p2 (p3 + 2 * Real.pi) : ℂ) ^ 2) := by
  have hm : (Matrix.scalar BdGIndex x - H_BdG r p1 p2 p3).submatrix
      (finProdFinEquiv (m := 2) (n := 2)).symm (finProdFinEquiv (m := 2) (n := 2)).symm =
      !![x - Real.sin p2, 0, -(Real.sin p1 - Complex.I * ((r * transverseWilson p1 p2 : ℝ) +
            Real.sin p3)), Complex.I * (1 - Real.cos p3 : ℝ);
        0, x - Real.sin p2, Complex.I * (1 - Real.cos p3 : ℝ),
          -(Real.sin p1 - Complex.I * ((r * transverseWilson p1 p2 : ℝ) - Real.sin p3));
        -(Real.sin p1 + Complex.I * ((r * transverseWilson p1 p2 : ℝ) + Real.sin p3)),
          -(Complex.I * (1 - Real.cos p3 : ℝ)), x + Real.sin p2, 0;
        -(Complex.I * (1 - Real.cos p3 : ℝ)),
          -(Real.sin p1 + Complex.I * ((r * transverseWilson p1 p2 : ℝ) - Real.sin p3)), 0,
          x + Real.sin p2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H_BdG, h_eff, h_tau, σ_x, σ_y, σ_z, finProdFinEquiv, Fin.divNat, Fin.modNat,
        Matrix.scalar_apply] <;> ring
  rw [← Matrix.det_submatrix_equiv_self (finProdFinEquiv (m := 2) (n := 2)).symm, hm, det_aux]
  have h1 : (branchEnergy r p1 p2 p3 : ℂ) ^ 2 = ((Real.sin p1 ^ 2 + Real.sin p2 ^ 2 +
      (r * transverseWilson p1 p2 + 2 * Real.sin (p3 / 2)) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, branchEnergy_sq, branchMass]
  have h2 : (branchEnergy r p1 p2 (p3 + 2 * Real.pi) : ℂ) ^ 2 = ((Real.sin p1 ^ 2 +
      Real.sin p2 ^ 2 + (r * transverseWilson p1 p2 - 2 * Real.sin (p3 / 2)) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, branchEnergy_sq, branchMass_add_two_pi]
  have h3 : ((Real.sin p3 : ℂ) ^ 2 + ((1 - Real.cos p3 : ℝ) : ℂ) ^ 2) =
      ((4 * Real.sin (p3 / 2) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
    congr 1
    have hc := four_mul_sin_half_sq p3
    have := Real.sin_sq_add_cos_sq p3
    linear_combination this - hc
  rw [h1, h2, h3]
  push_cast
  ring

/-- **The characteristic polynomial** of `H_BdG r p₁ p₂ p₃`, for all real `r` and all momenta. -/
theorem H_BdG_charpoly (r p1 p2 p3 : ℝ) :
    (H_BdG r p1 p2 p3).charpoly =
      (X ^ 2 - C ((branchEnergy r p1 p2 p3 : ℂ) ^ 2)) *
        (X ^ 2 - C ((branchEnergy r p1 p2 (p3 + 2 * Real.pi) : ℂ) ^ 2)) :=
  Polynomial.funext fun x ↦ by rw [Matrix.eval_charpoly, H_BdG_det_sub]; simp

/-- **The four eigenvalues with multiplicity**: `± E₊` and `± E₋`, where
`E_±² = sin² p₁ + sin² p₂ + (r W ± 2 sin (p₃ / 2))²` (`branchEnergy_sq`, `branchMass`,
`branchMass_add_two_pi`). -/
theorem H_BdG_charpoly_roots (r p1 p2 p3 : ℝ) :
    (H_BdG r p1 p2 p3).charpoly.roots =
      {(branchEnergy r p1 p2 p3 : ℂ), -(branchEnergy r p1 p2 p3 : ℂ),
        (branchEnergy r p1 p2 (p3 + 2 * Real.pi) : ℂ),
        -(branchEnergy r p1 p2 (p3 + 2 * Real.pi) : ℂ)} := by
  rw [← Polynomial.roots_multiset_prod_X_sub_C {(branchEnergy r p1 p2 p3 : ℂ), _, _, _},
    H_BdG_charpoly]
  congr 1
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, C_neg, C_pow]
  ring

/-- The determinant of `H_BdG` is the product of the two squared energies. -/
theorem H_BdG_det (r p1 p2 p3 : ℝ) :
    (H_BdG r p1 p2 p3).det =
      ((branchEnergy r p1 p2 p3 ^ 2 * branchEnergy r p1 p2 (p3 + 2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
  have h := H_BdG_det_sub r p1 p2 p3 0
  rw [map_zero, zero_sub, Matrix.det_neg, bdg_block_dim] at h
  push_cast
  linear_combination h

/-- **The zero energy condition.** `H_BdG` is singular exactly when `sin p₁ = sin p₂ = 0` and
`(r W)² = 2 (1 - cos p₃)`. -/
theorem H_BdG_det_eq_zero_iff (r p1 p2 p3 : ℝ) :
    (H_BdG r p1 p2 p3).det = 0 ↔ Real.sin p1 = 0 ∧ Real.sin p2 = 0 ∧
      (r * transverseWilson p1 p2) ^ 2 = 2 * (1 - Real.cos p3) := by
  have hc := four_mul_sin_half_sq p3
  rw [H_BdG_det, Complex.ofReal_eq_zero, branchEnergy_sq, branchEnergy_sq, branchMass,
    branchMass_add_two_pi, mul_eq_zero, ← hc]
  generalize r * transverseWilson p1 p2 = m
  generalize Real.sin (p3 / 2) = s
  constructor
  · rintro (h | h)
    · have h1 : m + 2 * s = 0 := by
        nlinarith [sq_nonneg (Real.sin p1), sq_nonneg (Real.sin p2), sq_nonneg (m + 2 * s)]
      refine ⟨by nlinarith [sq_nonneg (Real.sin p1), sq_nonneg (Real.sin p2)],
        by nlinarith [sq_nonneg (Real.sin p1), sq_nonneg (Real.sin p2)], ?_⟩
      linear_combination (m - 2 * s) * h1
    · have h1 : m - 2 * s = 0 := by
        nlinarith [sq_nonneg (Real.sin p1), sq_nonneg (Real.sin p2), sq_nonneg (m - 2 * s)]
      refine ⟨by nlinarith [sq_nonneg (Real.sin p1), sq_nonneg (Real.sin p2)],
        by nlinarith [sq_nonneg (Real.sin p1), sq_nonneg (Real.sin p2)], ?_⟩
      linear_combination (m + 2 * s) * h1
  · rintro ⟨h1, h2, h3⟩
    have h4 : (m + 2 * s) * (m - 2 * s) = 0 := by linear_combination h3
    rw [h1, h2]
    rcases mul_eq_zero.mp h4 with h | h
    · left; rw [h]; ring
    · right; rw [h]; ring

/-! ## The gapless points of the Brillouin torus -/

/-- The gapless points of `H_BdG r`, with each momentum in `(-π, π]`. Every point of the Brillouin
torus has exactly one representative of this kind, and `H_BdG` depends on the momenta only through
their sines and cosines. -/
def gaplessSet (r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1 ∈ Set.Ioc (-Real.pi) Real.pi ∧ p.2.1 ∈ Set.Ioc (-Real.pi) Real.pi ∧
    p.2.2 ∈ Set.Ioc (-Real.pi) Real.pi) ∧ (H_BdG r p.1 p.2.1 p.2.2).det = 0}

/-- The angles in `(-π, π]` with cosine `t`. -/
def cosLevel (t : ℝ) : Set ℝ := {θ | θ ∈ Set.Ioc (-Real.pi) Real.pi ∧ Real.cos θ = t}

private theorem cosLevel_of_abs_lt {t : ℝ} (ht : |t| < 1) :
    cosLevel t = {Real.arccos t, -Real.arccos t} := by
  obtain ⟨h1, h2⟩ := abs_lt.mp ht
  have h3 : Real.arccos t < Real.pi :=
    lt_of_le_of_ne (Real.arccos_le_pi t) fun h ↦ h1.not_ge (Real.arccos_eq_pi.mp h)
  have h4 := Real.cos_arccos h1.le h2.le
  ext θ
  simp only [cosLevel, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨ha, hb⟩, hc⟩
    rcases le_total 0 θ with h | h
    · left; rw [← hc, Real.arccos_cos h hb]
    · right; rw [← hc, ← Real.cos_neg, Real.arccos_cos (by linarith) (by linarith), neg_neg]
  · have := Real.arccos_nonneg t
    have := Real.pi_pos
    rintro (rfl | rfl)
    · exact ⟨⟨by linarith, h3.le⟩, h4⟩
    · exact ⟨⟨by linarith, by linarith⟩, by rw [Real.cos_neg, h4]⟩

private theorem ncard_cosLevel_of_abs_lt {t : ℝ} (ht : |t| < 1) : (cosLevel t).ncard = 2 := by
  rw [cosLevel_of_abs_lt ht, Set.ncard_pair]
  have : 0 < Real.arccos t := Real.arccos_pos.mpr (abs_lt.mp ht).2
  linarith

private theorem cosLevel_one : cosLevel 1 = {0} := by
  ext θ
  have hp := Real.pi_pos
  simp only [cosLevel, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨ha, hb⟩, hc⟩
    exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp hc
  · rintro rfl
    exact ⟨⟨by linarith, hp.le⟩, Real.cos_zero⟩

private theorem cosLevel_neg_one : cosLevel (-1) = {Real.pi} := by
  ext θ
  have hp := Real.pi_pos
  simp only [cosLevel, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨ha, hb⟩, hc⟩
    have h : Real.cos (θ - Real.pi) = 1 := by rw [Real.cos_sub_pi, hc, neg_neg]
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp h
    linarith
  · rintro rfl
    exact ⟨⟨by linarith, le_rfl⟩, Real.cos_pi⟩

private theorem cosLevel_of_lt {t : ℝ} (ht : t < -1) : cosLevel t = ∅ :=
  Set.eq_empty_of_forall_notMem fun θ hθ ↦ by linarith [hθ.2, Real.neg_one_le_cos θ]

/-- **All gapless points, for every `r`.** They are the origin, the points `(π, 0, p₃)` and
`(0, π, p₃)` with `cos p₃ = 1 - 2 r²`, and the points `(π, π, p₃)` with `cos p₃ = 1 - 8 r²`. -/
theorem gaplessSet_eq (r : ℝ) :
    gaplessSet r = {(0, 0, 0)} ∪ ({Real.pi} ×ˢ {0} ×ˢ cosLevel (1 - 2 * r ^ 2) ∪
      {0} ×ˢ {Real.pi} ×ˢ cosLevel (1 - 2 * r ^ 2) ∪
      {Real.pi} ×ˢ {Real.pi} ×ˢ cosLevel (1 - 8 * r ^ 2)) := by
  have hp := Real.pi_pos
  have hsin {θ : ℝ} (h : θ ∈ Set.Ioc (-Real.pi) Real.pi) (h0 : Real.sin θ = 0) :
      θ = 0 ∨ θ = Real.pi := by
    rcases h.2.lt_or_eq with h1 | h1
    · exact Or.inl ((Real.sin_eq_zero_iff_of_lt_of_lt h.1 h1).mp h0)
    · exact Or.inr h1
  ext ⟨x, y, z⟩
  simp only [gaplessSet, Set.mem_ofPred_eq, H_BdG_det_eq_zero_iff, Set.mem_union, Set.mem_prod,
    Set.mem_singleton_iff, Prod.mk.injEq, transverseWilson, cosLevel]
  constructor
  · rintro ⟨⟨hx, hy, hz⟩, h1, h2, h3⟩
    rcases hsin hx h1 with rfl | rfl <;> rcases hsin hy h2 with rfl | rfl <;>
      simp only [Real.cos_zero, Real.cos_pi] at h3
    · left
      have : z ∈ cosLevel 1 := ⟨hz, by linarith⟩
      rw [cosLevel_one] at this
      exact ⟨rfl, rfl, this⟩
    · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl, hz, by linarith⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl, hz, by linarith⟩))
    · exact Or.inr (Or.inr ⟨rfl, rfl, hz, by linarith⟩)
  · have h0 : (0 : ℝ) ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith, hp.le⟩
    have h1 : Real.pi ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith, le_rfl⟩
    rintro (⟨rfl, rfl, rfl⟩ | (⟨rfl, rfl, hz, h⟩ | ⟨rfl, rfl, hz, h⟩) | ⟨rfl, rfl, hz, h⟩)
    · refine ⟨⟨h0, h0, h0⟩, Real.sin_zero, Real.sin_zero, ?_⟩
      rw [Real.cos_zero]
      ring
    all_goals
      refine ⟨⟨by assumption, by assumption, hz⟩, by simp, by simp, ?_⟩
      simp only [Real.cos_zero, Real.cos_pi, h]
      ring

/-- **The origin is the only gapless point if and only if `1 < |r|`.** -/
theorem gaplessSet_eq_singleton_iff (r : ℝ) : gaplessSet r = {(0, 0, 0)} ↔ 1 < |r| := by
  have hp := Real.pi_pos
  constructor
  · intro h
    by_contra! hr
    have hr2 : r ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg r) hr
    have hm : ((Real.pi, 0, Real.arccos (1 - 2 * r ^ 2)) : ℝ × ℝ × ℝ) ∈ gaplessSet r := by
      rw [gaplessSet_eq]
      have := Real.arccos_nonneg (1 - 2 * r ^ 2)
      exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl, ⟨by linarith, Real.arccos_le_pi _⟩,
        Real.cos_arccos (by linarith) (by nlinarith)⟩))
    rw [h, Set.mem_singleton_iff, Prod.mk.injEq] at hm
    exact hp.ne' hm.1
  · intro hr
    have hr2 : 1 < r ^ 2 := by rw [← sq_abs]; exact one_lt_pow₀ hr two_ne_zero
    rw [gaplessSet_eq, cosLevel_of_lt (by linarith), cosLevel_of_lt (by linarith)]
    simp

/-- **The boundary case `|r| = 1`**, which includes `r = 1`: the gap also closes at `(π, 0, π)` and
at `(0, π, π)`. -/
theorem gaplessSet_of_abs_eq_one {r : ℝ} (hr : |r| = 1) :
    gaplessSet r = {(0, 0, 0), (Real.pi, 0, Real.pi), (0, Real.pi, Real.pi)} := by
  have hr2 : r ^ 2 = 1 := by rw [← sq_abs, hr, one_pow]
  rw [gaplessSet_eq, hr2, cosLevel_of_lt (show (1 : ℝ) - 8 * 1 < -1 by norm_num),
    show (1 : ℝ) - 2 * 1 = -1 by norm_num, cosLevel_neg_one]
  ext ⟨x, y, z⟩
  simp only [Set.mem_union, Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, Prod.mk.injEq]
  tauto

/-- **Without the Wilson term** the gap closes at the four points `(0 or π, 0 or π, 0)`. -/
theorem gaplessSet_zero :
    gaplessSet 0 = {(0, 0, 0), (Real.pi, 0, 0), (0, Real.pi, 0), (Real.pi, Real.pi, 0)} := by
  rw [gaplessSet_eq, show (1 : ℝ) - 2 * 0 ^ 2 = 1 by norm_num,
    show (1 : ℝ) - 8 * 0 ^ 2 = 1 by norm_num, cosLevel_one]
  ext ⟨x, y, z⟩
  simp only [Set.mem_union, Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  tauto

private theorem finite_cosLevel (t : ℝ) : (cosLevel t).Finite := by
  rcases lt_trichotomy t (-1) with h | rfl | h
  · rw [cosLevel_of_lt h]; exact Set.finite_empty
  · rw [cosLevel_neg_one]; exact Set.finite_singleton _
  rcases lt_trichotomy t 1 with h' | rfl | h'
  · rw [cosLevel_of_abs_lt (abs_lt.mpr ⟨h, h'⟩)]; exact Set.toFinite _
  · rw [cosLevel_one]; exact Set.finite_singleton _
  · have : cosLevel t = ∅ :=
      Set.eq_empty_of_forall_notMem fun θ hθ ↦ by linarith [hθ.2, Real.cos_le_one θ]
    rw [this]; exact Set.finite_empty

/-- **The number of gapless points for every `r`**, in terms of the number of solutions of
`cos p₃ = 1 - 2 r²` and of `cos p₃ = 1 - 8 r²` in `(-π, π]`. -/
theorem gaplessSet_ncard (r : ℝ) :
    (gaplessSet r).ncard =
      1 + (2 * (cosLevel (1 - 2 * r ^ 2)).ncard + (cosLevel (1 - 8 * r ^ 2)).ncard) := by
  have hp := Real.pi_pos.ne'
  have hf (a b t : ℝ) : (({a} ×ˢ {b} ×ˢ cosLevel t : Set (ℝ × ℝ × ℝ))).Finite :=
    (Set.finite_singleton a).prod ((Set.finite_singleton b).prod (finite_cosLevel t))
  have hn (a b t : ℝ) :
      (({a} ×ˢ {b} ×ˢ cosLevel t : Set (ℝ × ℝ × ℝ))).ncard = (cosLevel t).ncard := by
    rw [Set.ncard_prod, Set.ncard_prod, Set.ncard_singleton, Set.ncard_singleton, one_mul, one_mul]
  rw [gaplessSet_eq, Set.ncard_union_eq ?_ (Set.finite_singleton _)
      (((hf _ _ _).union (hf _ _ _)).union (hf _ _ _)),
    Set.ncard_union_eq ?_ ((hf _ _ _).union (hf _ _ _)) (hf _ _ _),
    Set.ncard_union_eq ?_ (hf _ _ _) (hf _ _ _), hn, hn, hn, Set.ncard_singleton]
  · ring
  all_goals
    rw [Set.disjoint_left]
    rintro ⟨x, y, z⟩
    simp only [Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Prod.mk.injEq]
    grind

/-- For `1/2 < |r| < 1` there are five gapless points, the origin included. -/
theorem gaplessSet_ncard_of_lt_one {r : ℝ} (h1 : 1 / 2 < |r|) (h2 : |r| < 1) :
    (gaplessSet r).ncard = 5 := by
  have h3 : 1 / 4 < r ^ 2 := by rw [← sq_abs]; nlinarith
  have h4 : r ^ 2 < 1 := by rw [← sq_abs]; nlinarith
  rw [gaplessSet_ncard, ncard_cosLevel_of_abs_lt (abs_lt.mpr ⟨by linarith, by linarith⟩),
    cosLevel_of_lt (by linarith), Set.ncard_empty]

/-- For `|r| = 1/2` there are six gapless points, the origin included. -/
theorem gaplessSet_ncard_of_eq_half {r : ℝ} (h : |r| = 1 / 2) : (gaplessSet r).ncard = 6 := by
  have h3 : r ^ 2 = 1 / 4 := by rw [← sq_abs, h]; norm_num
  rw [gaplessSet_ncard, h3, ncard_cosLevel_of_abs_lt (abs_lt.mpr ⟨by norm_num, by norm_num⟩),
    show (1 : ℝ) - 8 * (1 / 4) = -1 by norm_num, cosLevel_neg_one, Set.ncard_singleton]

/-- For `0 < |r| < 1/2` there are seven gapless points, the origin included. -/
theorem gaplessSet_ncard_of_lt_half {r : ℝ} (h1 : r ≠ 0) (h2 : |r| < 1 / 2) :
    (gaplessSet r).ncard = 7 := by
  have h3 : 0 < r ^ 2 := by positivity
  have h4 : r ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg r]
  rw [gaplessSet_ncard, ncard_cosLevel_of_abs_lt (abs_lt.mpr ⟨by linarith, by linarith⟩),
    ncard_cosLevel_of_abs_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)]

/-! ## The linear term at the origin -/

/-- The coefficient of `pᵢ` in the linear term of `H_BdG` at the origin: `σ₁ ⊗ 1`, `σ₃ ⊗ 1` and
`σ₂ ⊗ τ_z`. -/
def weylVelocity : Fin 3 → Matrix BdGIndex BdGIndex ℂ :=
  ![σ_x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ), σ_z ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ), σ_y ⊗ₖ σ_z]

private theorem hasDerivAt_sin_ray (p : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((Real.sin (t * p) : ℝ) : ℂ)) (p : ℂ) 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ Real.sin (t * p)) p 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const p).sin
  exact h.ofReal_comp

private theorem hasDerivAt_cos_ray (p : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.cos (t * p)) 0 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const p).cos

private theorem hasDerivAt_wilson_ray (r p q : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((r * transverseWilson (t * p) (t * q) : ℝ) : ℂ)) 0 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ r * (2 - Real.cos (t * p) - Real.cos (t * q)))
      (r * (0 - 0 - 0)) 0 :=
    (((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub (hasDerivAt_cos_ray p)).sub
      (hasDerivAt_cos_ray q)).const_mul r
  simp only [sub_zero, mul_zero] at h
  have h' : HasDerivAt (fun t : ℝ ↦ r * transverseWilson (t * p) (t * q)) 0 0 := h
  simpa only [Complex.ofReal_zero] using h'.ofReal_comp

private theorem hasDerivAt_one_sub_cos_ray (p : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((1 - Real.cos (t * p) : ℝ) : ℂ)) 0 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos (t * p)) (0 - 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_cos_ray p)
  rw [sub_zero] at h
  simpa only [Complex.ofReal_zero] using h.ofReal_comp

private theorem hasDerivAt_entry {f g m s o : ℝ → ℂ} {a b c : ℂ} (hf : HasDerivAt f a 0)
    (hg : HasDerivAt g b 0) (hm : HasDerivAt m 0 0) (hs : HasDerivAt s c 0)
    (ho : HasDerivAt o 0 0) (x y z u v w : ℂ) :
    HasDerivAt (fun t ↦ f t * x * u + g t * z * u + y * (m t * u + (s t * v + o t * w)))
      (a * x * u + b * z * u + y * (c * v)) 0 := by
  have h := (((hf.mul_const x).mul_const u).add ((hg.mul_const z).mul_const u)).add
    (((hm.mul_const u).add ((hs.mul_const v).add (ho.mul_const w))).const_mul y)
  exact h.congr_deriv (by ring)

/-- **The linear term at the origin**: the derivative of `H_BdG` along the ray
`t ↦ t (p₁, p₂, p₃)` is `p₁ σ₁ ⊗ 1 + p₂ σ₃ ⊗ 1 + p₃ σ₂ ⊗ τ_z`, entry by entry, for every
`r`. -/
theorem H_BdG_hasDerivAt_origin (r p1 p2 p3 : ℝ) (i j : BdGIndex) :
    HasDerivAt (fun t : ℝ ↦ H_BdG r (t * p1) (t * p2) (t * p3) i j)
      (((p1 : ℂ) • weylVelocity 0 + (p2 : ℂ) • weylVelocity 1 + (p3 : ℂ) • weylVelocity 2) i j)
      0 := by
  obtain ⟨a, b⟩ := i
  obtain ⟨c, d⟩ := j
  refine (hasDerivAt_entry (hasDerivAt_sin_ray p1) (hasDerivAt_sin_ray p2)
    (hasDerivAt_wilson_ray r p1 p2) (hasDerivAt_sin_ray p3) (hasDerivAt_one_sub_cos_ray p3)
    (σ_x a c) (σ_y a c) (σ_z a c) (if b = d then 1 else 0) (σ_z b d) (σ_x b d)).congr_deriv ?_
  change _ = (p1 : ℂ) * (σ_x a c * (1 : Matrix (Fin 2) (Fin 2) ℂ) b d) +
    (p2 : ℂ) * (σ_z a c * (1 : Matrix (Fin 2) (Fin 2) ℂ) b d) + (p3 : ℂ) * (σ_y a c * σ_z b d)
  rw [Matrix.one_apply]
  ring

/-- **The handedness is minus the chiral charge.** The product of the three velocity matrices at the
origin is `-i q_A(0)`. A Weyl term `∑ pᵢ Aᵢ` of handedness `χ = ± 1` has `A₁ A₂ A₃ = i χ`, so the
two values `± 1` of the chiral charge at the origin carry opposite handedness. -/
theorem weylVelocity_mul :
    weylVelocity 0 * weylVelocity 1 * weylVelocity 2 = (-Complex.I) • q_A 0 := by
  have h1 : σ_x * σ_z * σ_y = (-Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σ_x, σ_y, σ_z]
  have h2 : q_A 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ σ_z := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [q_A, q_tau, Matrix.one_apply]
  change σ_x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) * σ_z ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) *
    σ_y ⊗ₖ σ_z = _
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h1, h2, one_mul, one_mul,
    Matrix.smul_kronecker]

/-- The particle-hole matrix `1 ⊗ τ_x`. -/
def nambuSwap : Matrix BdGIndex BdGIndex ℂ :=
  fun i j ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) i.1 j.1 * σ_x i.2 j.2

/-- **Particle-hole symmetry.** With `U = 1 ⊗ τ_x`, the complex conjugate of `H_BdG` at `-p` is
`-U H_BdG(p) U`. -/
theorem H_BdG_particleHole (r p1 p2 p3 : ℝ) :
    (H_BdG r (-p1) (-p2) (-p3)).map (starRingEnd ℂ) =
      -(nambuSwap * H_BdG r p1 p2 p3 * nambuSwap) := by
  have hW : transverseWilson (-p1) (-p2) = transverseWilson p1 p2 := by simp [transverseWilson]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [nambuSwap, H_BdG, h_eff, h_tau, hW, σ_x, σ_y, σ_z, Matrix.mul_apply,
      Fintype.sum_prod_type, -Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring_nf

/-- The particle-hole matrix exchanges the two values of the chiral charge at the origin. -/
theorem nambuSwap_mul_q_A : nambuSwap * q_A 0 * nambuSwap = -q_A 0 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [nambuSwap, q_A, q_tau, σ_x, σ_z, Matrix.mul_apply, Fintype.sum_prod_type]

/-- Concrete instances: one gapless point at `r = 2`, more than one at `r = 1`. -/
example : gaplessSet 2 = {(0, 0, 0)} ∧ gaplessSet 1 ≠ {(0, 0, 0)} := by
  rw [gaplessSet_eq_singleton_iff, Ne, gaplessSet_eq_singleton_iff]
  norm_num

end SKEFTHawking.BdGWeylNodes
