import SKEFTHawking.TopologicalBand.TorusMonopole
import SKEFTHawking.TopologicalBand.BlochFrameOfD
import SKEFTHawking.GoltermanShamir

/-!
# A band with one positive and one negative cube

The two-band model `H(x, y, z) = d(x, y, z) · σ` with

`d = (sin x + cos x, sin y + cos y, 2 - (cos x - sin x) - (cos y - sin y) - cos z)`

is sampled on the grid with `4 × 4 × 2` points and momenta `2π j/4`, `2π j/4`, `2π j/2`. Its lower
band has exactly one cube of charge `+1` and one of charge `-1`; all other thirty cubes have charge
zero (`cubeCharge_weylLinks`, `card_cubeCharge_weylLinks`). The Chern numbers of the two slices are
`1` and `0` (`latticeChern_weylLinks`). `cubeCharge_of_lowerBand` shows that the charges belong to
the band: every choice of nonzero lower-band eigenvectors gives the same numbers.

**Origin of the grid.** Since `sin x + cos x = √2 sin(x + π/4)`, this is the usual model of two Weyl
nodes with the origin of `x` and `y` moved by `π/4` and rescaled coefficients. On a grid through the
symmetric point `x = y = 0` of the usual form, the states above and below a node on that line are
orthogonal, the overlap is zero and the link is not defined. The shift avoids this.

**The certificate.** All entries of `d` on the grid are integers. The argument of each overlap is
`0` or `±θ` with `θ = arctan (2/(d₃ + ‖d‖)²)` between `0` and `π/2`, and `θ` is above `π/4` exactly
when `d₃ < 0`. These bounds fix every branch correction. No angle is evaluated numerically.

**Scope.** The statement is about the grid. It is a remark, not proved here, that the continuum
model has two zeros of `d`, at `x = y = -π/4` and `cos z = 2 - 2√2`, and that they lie in the two
charged cubes. Interactions are not covered.

Credit as in `TorusMonopole.lean`.
-/

set_option autoImplicit false

namespace SKEFTHawking.TopologicalBand

open Matrix SKEFTHawking.Topological

/-! ## The model and its values on the grid -/

/-- The `d` vector of the model at real momenta. -/
noncomputable def weylBand (x y z : ℝ) : Fin 3 → ℝ :=
  ![Real.sin x + Real.cos x, Real.sin y + Real.cos y,
    2 - (Real.cos x - Real.sin x) - (Real.cos y - Real.sin y) - Real.cos z]

/-- The `d` vector at the grid point `k`, with momenta `2π j/4`, `2π j/4`, `2π j/2`. -/
noncomputable def weylGrid (k : Torus3 4 4 2) : Fin 3 → ℝ :=
  weylBand (2 * Real.pi / 4 * (k.1.1.val : ℝ)) (2 * Real.pi / 4 * (k.1.2.val : ℝ))
    (2 * Real.pi / 2 * (k.2.val : ℝ))

/-- The value of `sin + cos` at the momentum `2π j/4`. -/
private def sgn (j : ZMod 4) : ℤ := if j.val < 2 then 1 else -1

/-- The value of `cos - sin` at the momentum `2π j/4`. -/
private def dif (j : ZMod 4) : ℤ := if j.val = 1 ∨ j.val = 2 then -1 else 1

/-- The third component of `d` on the grid. -/
private def mass (k : Torus3 4 4 2) : ℤ := 1 + 2 * k.2.val - dif k.1.1 - dif k.1.2

private theorem sin_add_cos (j : ZMod 4) :
    Real.sin (2 * Real.pi / 4 * (j.val : ℝ)) + Real.cos (2 * Real.pi / 4 * (j.val : ℝ)) =
        (sgn j : ℝ) ∧
      Real.cos (2 * Real.pi / 4 * (j.val : ℝ)) - Real.sin (2 * Real.pi / 4 * (j.val : ℝ)) =
        (dif j : ℝ) := by
  have h := j.val_lt
  unfold sgn dif
  generalize j.val = n at h ⊢
  have e1 : 2 * Real.pi / 4 * (1 : ℕ) = Real.pi / 2 := by push_cast; ring
  have e2 : 2 * Real.pi / 4 * (2 : ℕ) = Real.pi := by push_cast; ring
  have e3 : 2 * Real.pi / 4 * (3 : ℕ) = Real.pi / 2 + Real.pi := by push_cast; ring
  interval_cases n
  · simp
  · rw [e1]; simp
  · rw [e2]; simp
  · rw [e3, Real.sin_add_pi, Real.cos_add_pi]; simp

private theorem weylGrid_eq (k : Torus3 4 4 2) :
    weylGrid k = ![(sgn k.1.1 : ℝ), (sgn k.1.2 : ℝ), (mass k : ℝ)] := by
  have hz : Real.cos (2 * Real.pi / 2 * (k.2.val : ℝ)) = 1 - 2 * (k.2.val : ℝ) := by
    have h := k.2.val_lt
    generalize k.2.val = n at h ⊢
    interval_cases n
    · simp
    · have : 2 * Real.pi / 2 * (1 : ℕ) = Real.pi := by push_cast; ring
      rw [this]; norm_num
  rw [weylGrid, weylBand, (sin_add_cos _).1, (sin_add_cos _).1, (sin_add_cos _).2,
    (sin_add_cos _).2, hz]
  congr 3
  unfold mass
  push_cast
  ring

private theorem sgn_sq (j : ZMod 4) : (sgn j : ℝ) * sgn j = 1 := by
  have h : ∀ j : ZMod 4, sgn j * sgn j = 1 := by decide
  exact_mod_cast h j

/-! ## The links -/

/-- The link field of the lower band of the model, from the eigenvectors `lbVec`. -/
noncomputable def weylLinks : LinkField3 4 4 2 := linkOfStates fun k => lbVec (weylGrid k)

/-- The angle that occurs on a link, as a function of the third component of `d`. -/
private noncomputable def theta (u : ℝ) : ℝ := Real.arctan (2 / (u + √(2 + u ^ 2)) ^ 2)

private theorem add_sqrt_pos (u : ℝ) : 0 < u + √(2 + u ^ 2) := by
  have h : |u| < √(2 + u ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
  linarith [neg_abs_le u]

private theorem theta_pos (u : ℝ) : 0 < theta u := by
  have := add_sqrt_pos u
  exact Real.arctan_pos.2 (by positivity)

private theorem theta_lt (u : ℝ) : theta u < Real.pi / 2 := Real.arctan_lt_pi_div_two _

private theorem theta_lt_of_pos {u : ℝ} (hu : 0 < u) : theta u < Real.pi / 4 := by
  have h := add_sqrt_pos u
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 + u ^ 2 by positivity)
  rw [theta, ← Real.arctan_one]
  refine Real.arctan_lt_arctan_iff.2 ((div_lt_one (by positivity)).2 ?_)
  nlinarith [Real.sqrt_nonneg (2 + u ^ 2)]

private theorem lt_theta_of_neg {u : ℝ} (hu : u < 0) : Real.pi / 4 < theta u := by
  have h := add_sqrt_pos u
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 + u ^ 2 by positivity)
  rw [theta, ← Real.arctan_one]
  refine Real.arctan_lt_arctan_iff.2 ((one_lt_div (by positivity)).2 ?_)
  nlinarith

/-- The factor of `theta` in the link argument. -/
private def coeff (μ : Fin 3) (k : Torus3 4 4 2) : ℤ :=
  match μ with
  | 0 => if sgn (k.1.1 + 1) = sgn k.1.1 then 0 else -(sgn k.1.1 * sgn k.1.2)
  | 1 => if sgn (k.1.2 + 1) = sgn k.1.2 then 0 else sgn k.1.1 * sgn k.1.2
  | 2 => 0

private theorem norm_grid (k : Torus3 4 4 2) :
    √(dNormSq (weylGrid k)) = √(2 + (mass k : ℝ) ^ 2) := by
  have h1 := sgn_sq k.1.1
  have h2 := sgn_sq k.1.2
  congr 1
  rw [weylGrid_eq, dNormSq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

/-- The cases for one link: either both planar components stay, or exactly one changes its sign and
the third component stays. -/
private theorem link_cases : ∀ (μ : Fin 3) (k : Torus3 4 4 2),
    (sgn (k + shiftVec3 μ).1.1 = sgn k.1.1 ∧ sgn (k + shiftVec3 μ).1.2 = sgn k.1.2 ∧
      coeff μ k = 0) ∨
    (mass (k + shiftVec3 μ) = mass k ∧
      ((sgn (k + shiftVec3 μ).1.1 = -sgn k.1.1 ∧ sgn (k + shiftVec3 μ).1.2 = sgn k.1.2 ∧
        coeff μ k = -(sgn k.1.1 * sgn k.1.2)) ∨
      (sgn (k + shiftVec3 μ).1.1 = sgn k.1.1 ∧ sgn (k + shiftVec3 μ).1.2 = -sgn k.1.2 ∧
        coeff μ k = sgn k.1.1 * sgn k.1.2))) := by
  decide +kernel

private theorem arg_of_parts {z : ℂ} {s u : ℝ} (hs : s = 1 ∨ s = -1)
    (hre : z.re = (u + √(2 + u ^ 2)) ^ 2) (him : z.im = 2 * s) :
    0 < z.re ∧ Complex.arg z = s * theta u := by
  have hg := add_sqrt_pos u
  have hpos : 0 < z.re := by rw [hre]; positivity
  refine ⟨hpos, ?_⟩
  rw [arg_eq_arctan_of_re_pos hpos, hre, him, theta]
  rcases hs with rfl | rfl
  · rw [mul_one, one_mul]
  · rw [mul_neg_one, neg_div, Real.arctan_neg, neg_one_mul]

private theorem overlap_spec (μ : Fin 3) (k : Torus3 4 4 2) :
    0 < (frameOverlap (lbVec (weylGrid k)) (lbVec (weylGrid (k + shiftVec3 μ)))).re ∧
      Complex.arg (frameOverlap (lbVec (weylGrid k)) (lbVec (weylGrid (k + shiftVec3 μ)))) =
        (coeff μ k : ℝ) * theta (mass k) := by
  have hgg := mul_pos (add_sqrt_pos (mass k)) (add_sqrt_pos (mass (k + shiftVec3 μ)))
  have h1 := sgn_sq k.1.1
  have h2 := sgn_sq k.1.2
  have hre := lbOverlap_re (weylGrid k) (weylGrid (k + shiftVec3 μ))
  have him := lbOverlap_im (weylGrid k) (weylGrid (k + shiftVec3 μ))
  rw [norm_grid, norm_grid] at hre
  generalize frameOverlap (lbVec (weylGrid k)) (lbVec (weylGrid (k + shiftVec3 μ))) = o at *
  rw [weylGrid_eq k, weylGrid_eq (k + shiftVec3 μ)] at hre him
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hre him
  have hsign : ∀ a b : ZMod 4, sgn a * sgn b = 1 ∨ sgn a * sgn b = -1 := by decide
  rcases link_cases μ k with ⟨e1, e2, e3⟩ | ⟨e0, ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩⟩
  · rw [e1, e2] at hre him
    have hpos : 0 < o.re := by rw [hre]; linarith
    refine ⟨hpos, ?_⟩
    rw [arg_eq_arctan_of_re_pos hpos, him, e3, mul_comm, sub_self]
    simp
  · rw [e0, e1, e2] at hre
    rw [e1, e2] at him
    rw [e3]
    refine arg_of_parts ?_ ?_ ?_
    · rcases hsign k.1.1 k.1.2 with h | h <;> rw [h] <;> simp
    · rw [hre]; push_cast; linear_combination h2 - h1
    · rw [him]; push_cast; ring
  · rw [e0, e1, e2] at hre
    rw [e1, e2] at him
    rw [e3]
    refine arg_of_parts ?_ ?_ ?_
    · rcases hsign k.1.1 k.1.2 with h | h <;> rw [h] <;> simp
    · rw [hre]; push_cast; linear_combination h1 - h2
    · rw [him]; push_cast; ring

private theorem arg_weylLinks (μ : Fin 3) (k : Torus3 4 4 2) :
    Complex.arg (weylLinks μ k : ℂ) = (coeff μ k : ℝ) * theta (mass k) :=
  (arg_phase _).trans (overlap_spec μ k).2

/-- **The states of the lower band have nonzero overlaps** on all links of the grid, so the links
are the phases of the band and not a convention. -/
theorem weylLinks_overlap_ne (μ : Fin 3) (k : Torus3 4 4 2) :
    frameOverlap (lbVec (weylGrid k)) (lbVec (weylGrid (k + shiftVec3 μ))) ≠ 0 := by
  intro h
  have := (overlap_spec μ k).1
  rw [h] at this
  exact lt_irrefl _ this

/-! ## The branch corrections -/

/-- The four terms of a square in the plane `(0,1)`: none, two opposite ones, or four equal ones,
and the four equal ones have `d₃ < 0` at one square only. -/
private theorem square_cases : ∀ k : Torus3 4 4 2, k ≠ ((3, 3), 0) →
    (coeff 0 k = 0 ∧ coeff 0 (k + shiftVec3 1) = 0 ∧
      (coeff 1 (k + shiftVec3 0) = 0 ∧ coeff 1 k = 0 ∨
        coeff 1 (k + shiftVec3 0) = 1 ∧ coeff 1 k = 1 ∨
        coeff 1 (k + shiftVec3 0) = -1 ∧ coeff 1 k = -1)) ∨
    (coeff 1 k = 0 ∧ coeff 1 (k + shiftVec3 0) = 0 ∧
      (coeff 0 (k + shiftVec3 1) = 1 ∧ coeff 0 k = 1 ∨
        coeff 0 (k + shiftVec3 1) = -1 ∧ coeff 0 k = -1)) ∨
    ((0 < mass k ∧ 0 < mass (k + shiftVec3 0) ∧ 0 < mass (k + shiftVec3 1)) ∧
      ((coeff 0 k = 1 ∧ coeff 1 (k + shiftVec3 0) = 1 ∧ coeff 0 (k + shiftVec3 1) = -1 ∧
          coeff 1 k = -1) ∨
        (coeff 0 k = -1 ∧ coeff 1 (k + shiftVec3 0) = -1 ∧ coeff 0 (k + shiftVec3 1) = 1 ∧
          coeff 1 k = 1))) := by
  decide +kernel

private theorem branch_horizontal (k : Torus3 4 4 2) :
    plaquetteBranch3 weylLinks 0 1 k = if k = ((3, 3), 0) then -1 else 0 := by
  have hpi := Real.pi_pos
  have p0 := theta_pos (mass k)
  have p1 := theta_pos (mass (k + shiftVec3 0))
  have p2 := theta_pos (mass (k + shiftVec3 1))
  have l0 := theta_lt (mass k)
  have l1 := theta_lt (mass (k + shiftVec3 0))
  have l2 := theta_lt (mass (k + shiftVec3 1))
  rw [plaquetteBranch3, rawCurl3, arg_weylLinks, arg_weylLinks, arg_weylLinks, arg_weylLinks]
  split_ifs with hk
  · subst hk
    have c : coeff 0 ((3, 3), 0) = -1 ∧ coeff 1 (((3, 3), 0) + shiftVec3 0) = -1 ∧
        coeff 0 (((3, 3), 0) + shiftVec3 1) = 1 ∧ coeff 1 ((3, 3), 0) = 1 ∧
        mass ((3, 3), 0) = -1 ∧ mass (((3, 3), 0) + shiftVec3 0) = -1 ∧
        mass (((3, 3), 0) + shiftVec3 1) = -1 := by decide +kernel
    obtain ⟨c1, c2, c3, c4, m1, m2, m3⟩ := c
    have hq := lt_theta_of_neg (u := ((-1 : ℤ) : ℝ)) (by norm_num)
    have hl := theta_lt ((-1 : ℤ) : ℝ)
    rw [c1, c2, c3, c4, m1, m2, m3, branchIndex, toIocDiv_eq_iff, Set.mem_Ioc]
    push_cast at hq hl ⊢
    simp only [neg_one_zsmul, sub_neg_eq_add]
    constructor <;> linarith
  · rcases square_cases k hk with ⟨c1, c3, ⟨c2, c4⟩ | ⟨c2, c4⟩ | ⟨c2, c4⟩⟩ |
      ⟨c4, c2, ⟨c3, c1⟩ | ⟨c3, c1⟩⟩ | ⟨⟨m1, m2, m3⟩, ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩⟩ <;>
      rw [c1, c2, c3, c4] <;> push_cast <;> refine branchIndex_eq_zero_of ?_ ?_ <;>
      first
      | linarith
      | linarith [theta_lt_of_pos (Int.cast_pos.2 m1), theta_lt_of_pos (Int.cast_pos.2 m2),
          theta_lt_of_pos (Int.cast_pos.2 m3)]

private theorem coeff_cases (μ : Fin 3) (k : Torus3 4 4 2) :
    coeff μ k = 0 ∨ coeff μ k = 1 ∨ coeff μ k = -1 := by
  revert μ k
  decide +kernel

private theorem branch_vertical (μ : Fin 3) (k : Torus3 4 4 2)
    (h : coeff μ (k + shiftVec3 2) = coeff μ k) :
    plaquetteBranch3 weylLinks μ 2 k = 0 ∧ plaquetteBranch3 weylLinks 2 μ k = 0 := by
  have hpi := Real.pi_pos
  have p0 := theta_pos (mass k)
  have p1 := theta_pos (mass (k + shiftVec3 2))
  have l0 := theta_lt (mass k)
  have l1 := theta_lt (mass (k + shiftVec3 2))
  have hz (k' : Torus3 4 4 2) : Complex.arg (weylLinks 2 k' : ℂ) = 0 := by
    rw [arg_weylLinks]; simp [coeff]
  unfold plaquetteBranch3 rawCurl3
  rw [hz, hz, arg_weylLinks μ, arg_weylLinks μ, h]
  rcases coeff_cases μ k with c | c | c <;> rw [c] <;> push_cast <;>
    constructor <;> refine branchIndex_eq_zero_of ?_ ?_ <;> linarith

/-! ## The charges -/

/-- **One positive and one negative cube.** The lower band has charge `-1` in the cube at
`((3, 3), 0)`, charge `+1` in the cube at `((3, 3), 1)`, and charge zero in the other thirty
cubes. -/
theorem cubeCharge_weylLinks (k : Torus3 4 4 2) :
    cubeCharge weylLinks k =
      if k = ((3, 3), 1) then 1 else if k = ((3, 3), 0) then -1 else 0 := by
  have hc : ∀ (μ : Fin 3) (k : Torus3 4 4 2), coeff μ (k + shiftVec3 2) = coeff μ k := by
    decide +kernel
  rw [cubeCharge, branch_horizontal, branch_horizontal, (branch_vertical 1 _ (hc 1 _)).1,
    (branch_vertical 1 _ (hc 1 _)).1, (branch_vertical 0 _ (hc 0 _)).2,
    (branch_vertical 0 _ (hc 0 _)).2]
  revert k
  decide +kernel

/-- Exactly one cube has charge `+1`, exactly one has charge `-1`, and no cube has another nonzero
charge. -/
theorem card_cubeCharge_weylLinks :
    (Finset.univ.filter fun k => cubeCharge weylLinks k = 1).card = 1 ∧
      (Finset.univ.filter fun k => cubeCharge weylLinks k = -1).card = 1 ∧
      (Finset.univ.filter fun k => cubeCharge weylLinks k ≠ 0).card = 2 := by
  simp only [cubeCharge_weylLinks]
  decide +kernel

/-- **The Chern numbers of the two slices are `1` and `0`.** The jump across the lower layer is
`-1`, the charge of that layer. -/
theorem latticeChern_weylLinks :
    latticeChern 4 4 (slice weylLinks 0) = 1 ∧ latticeChern 4 4 (slice weylLinks 1) = 0 := by
  simp only [latticeChern, plaquetteBranch_slice, branch_horizontal]
  decide +kernel

/-! ## The charges belong to the band -/

/-- The states are eigenvectors of `H = d · σ` at the lower energy `-‖d‖`, the two energies are
different, and the states are not zero. -/
theorem weylGrid_lowerBand (k : Torus3 4 4 2) :
    blochPauli (weylGrid k) *ᵥ lbVec (weylGrid k) =
        (-(√(dNormSq (weylGrid k))) : ℂ) • lbVec (weylGrid k) ∧
      0 < √(dNormSq (weylGrid k)) ∧ lbVec (weylGrid k) ≠ 0 := by
  have hg : 0 < √(dNormSq (weylGrid k)) + weylGrid k 2 := by
    rw [norm_grid, weylGrid_eq]
    have := add_sqrt_pos (mass k)
    simp only [Matrix.cons_val]
    linarith
  refine ⟨blochPauli_mulVec_lbVec _, sqrt_dNormSq_pos_of hg, fun h => ?_⟩
  have := selfNormSq_lbVec_pos hg
  rw [h] at this
  simp [selfNormSq] at this

/-- **The charges do not depend on the choice of eigenvectors.** Any nonzero lower-band eigenvectors
on the grid have the same cube charges. -/
theorem cubeCharge_of_lowerBand {u : Torus3 4 4 2 → Fin 2 → ℂ} (hu : ∀ k, u k ≠ 0)
    (hH : ∀ k, blochPauli (weylGrid k) *ᵥ u k = (-(√(dNormSq (weylGrid k))) : ℂ) • u k)
    (k : Torus3 4 4 2) :
    cubeCharge (linkOfStates u) k =
      if k = ((3, 3), 1) then 1 else if k = ((3, 3), 0) then -1 else 0 := by
  have hex (k : Torus3 4 4 2) : ∃ c : ℂ, c ≠ 0 ∧ u k = fun i => c * lbVec (weylGrid k) i := by
    have hg : 0 < weylGrid k 2 + √(dNormSq (weylGrid k)) := by
      rw [norm_grid, weylGrid_eq]
      have := add_sqrt_pos (mass k)
      simpa only [Matrix.cons_val] using this
    have hg0 : ((weylGrid k 2 + √(dNormSq (weylGrid k)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hg.ne'
    have h0 := congrFun (hH k) 0
    simp only [blochPauli, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.smul_apply, smul_eq_mul] at h0
    have he : u k = fun i => -(u k 1) / ((weylGrid k 2 + √(dNormSq (weylGrid k)) : ℝ) : ℂ) *
        lbVec (weylGrid k) i := by
      funext i
      fin_cases i
      · simp only [lbVec, Fin.zero_eta, Matrix.cons_val_zero]
        rw [div_mul_eq_mul_div, eq_div_iff hg0]
        push_cast
        linear_combination h0
      · simp only [lbVec, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [div_mul_eq_mul_div, eq_div_iff hg0]
        ring
    refine ⟨_, fun hz => hu k ?_, he⟩
    rw [he, hz]
    funext i
    simp
  choose c hc0 hc using hex
  have hu' : linkOfStates u = gaugeTransform3 (fun k => phase (c k)) weylLinks := by
    rw [weylLinks, ← linkOfStates_smul weylLinks_overlap_ne hc0]
    exact congrArg linkOfStates (funext hc)
  rw [hu', cubeCharge_gaugeInvariant, cubeCharge_weylLinks]

/-! ## Controls for the restated no-go theorems

`LatticeHamiltonian.nogo_contrapositive` and `GoltermanShamir.gs_nogo_contrapositive_bundle` have a
no-go about the spectrum of the given model as a hypothesis. The instances below satisfy all
hypotheses with a chiral model, so the two statements are not empty. -/

section Controls

open LatticeHamiltonian GoltermanShamir

/-- The numbers of positive and of negative charges, with multiplicity, in the layer of cubes at
height `t`. This is a count of cubes and not a spectrum of Weyl fermions. -/
noncomputable def layerCharges (M : LinkField3 4 4 2 × ZMod 2) : WeylSpectrum where
  n_left := ∑ p : Torus 4 4, (cubeCharge M.1 (p, M.2)).toNat
  n_right := ∑ p : Torus 4 4, (-cubeCharge M.1 (p, M.2)).toNat

/-- **A layer with equal Chern numbers on both sides has as many positive as negative charges.** -/
theorem layerCharges_isVectorLike (M : LinkField3 4 4 2 × ZMod 2)
    (h : latticeChern 4 4 (slice M.1 (M.2 + 1)) = latticeChern 4 4 (slice M.1 M.2)) :
    (layerCharges M).isVectorLike := by
  have h1 := latticeChern_slice_succ_sub M.1 M.2
  rw [h, sub_self] at h1
  have h2 : ((∑ p : Torus 4 4, (cubeCharge M.1 (p, M.2)).toNat : ℕ) : ℤ) -
      ((∑ p : Torus 4 4, (-cubeCharge M.1 (p, M.2)).toNat : ℕ) : ℤ) = 0 := by
    push_cast
    rw [← Finset.sum_sub_distrib, h1]
    exact Finset.sum_congr rfl fun p _ => Int.toNat_sub_toNat_neg _
  change (_ : ℕ) = _
  exact_mod_cast sub_eq_zero.1 h2

/-- The lower layer of the example is chiral in this count: no positive and one negative charge. -/
theorem layerCharges_weylLinks_isChiral : (layerCharges (weylLinks, 0)).isChiral := by
  unfold WeylSpectrum.isChiral layerCharges
  simp only [cubeCharge_weylLinks]
  decide +kernel

/-- `nogo_contrapositive` applied to layers, with a no-go that is proved and a chiral layer. -/
example : ∃ _ : Fin 9, ¬ latticeChern 4 4 (slice weylLinks (0 + 1)) =
    latticeChern 4 4 (slice weylLinks 0) :=
  nogo_contrapositive layerCharges
    (fun _ M => latticeChern 4 4 (slice M.1 (M.2 + 1)) = latticeChern 4 4 (slice M.1 M.2))
    (fun M h => layerCharges_isVectorLike M (h 0)) (weylLinks, 0) layerCharges_weylLinks_isChiral

/-- Hopping with the same amplitude between all sites of the line. The kernel is not zero and
translation invariant, and it has no finite range. -/
private def constantModel : LatticeModel := ⟨1, one_pos, 1, one_pos, fun _ _ => 1⟩

private instance : NeZero constantModel.n := ⟨one_ne_zero⟩

private theorem not_C1_constantModel : ¬ C1_smooth_bloch constantModel := by
  rintro ⟨-, R, hR⟩
  exact one_ne_zero (α := Matrix (Fin 1) (Fin 1) ℂ) (hR (fun _ => R + 1) ⟨⟨0, one_pos⟩, by omega⟩)

open Classical in
/-- `gs_nogo_contrapositive_bundle` applied to an assignment of spectra for which the no-go is
proved and a model with a chiral spectrum. The assignment gives no Weyl fermions to the models with
C1 and one left-handed Weyl fermion to the others. The model has a nonzero kernel; a nonzero kernel
alone does not exclude the conditions, since they hold for `hoppingModel`. -/
example : IsEmpty (GSConditionsBundle constantModel) ∧ constantModel.kernel ≠ 0 ∧
    Nonempty (GSConditionsBundle hoppingModel) ∧ hoppingModel.kernel ≠ 0 := by
  refine ⟨gs_nogo_contrapositive_bundle
    (fun M => if C1_smooth_bloch M then ⟨0, 0⟩ else ⟨1, 0⟩) (fun M _ h => ?_) constantModel ?_,
    fun h => one_ne_zero (α := Matrix (Fin 1) (Fin 1) ℂ) (congrFun (congrFun h 0) 0),
    hoppingModel_bundle, hoppingModel_kernel_ne_zero⟩
  · rw [ite_eq_left h.c1]
    rfl
  · rw [ite_eq_right not_C1_constantModel]
    exact one_ne_zero

end Controls

end SKEFTHawking.TopologicalBand
