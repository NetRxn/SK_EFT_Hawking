import SKEFTHawking.TopologicalBand.BlochFrame
import SKEFTHawking.TopologicalBand.ArgSectors

/-!
# Charges of cubes on a three-dimensional momentum grid

A link field assigns a phase to each of the three links that leave a point of the finite periodic
grid `ZMod N₀ × ZMod N₁ × ZMod N₂`. Each square has an angle in `(-π, π]`, the principal argument of
the product of its four links, as in `FHSLatticeGauge` for two dimensions. The charge of a cube is
the sum of the angles of its six faces with outward orientation, divided by `2π`.

* `cubeFlux_eq_two_pi_mul_cubeCharge`: the charge is an integer, because the six oriented faces use
  each edge twice, once in each direction.
* `cubeCharge_gaugeInvariant`: a change of phases at the points does not change it.
* `sum_cubeCharge_eq_zero`: the charges of all cubes add up to zero, because each face belongs to
  two cubes with opposite orientation. No hypothesis is used.
* `exists_cubeCharge_neg` and `exists_cubeCharge_pos`: if one cube has a positive charge, another
  one has a negative charge, and conversely.
* `latticeChern_slice_succ_sub` and `latticeChern_slice_add_sub`: the two-dimensional Chern number
  `latticeChern` of the slice at height `k₂ + n`, minus the one at height `k₂`, is the sum of the
  charges of all cubes between the two slices.
* `exists_cubeCharge_ne_zero_of_latticeChern_ne`: a change of the Chern number between neighbouring
  slices forces a charged cube between them.
* `cubeCharge_eq_zero_of_small`: if the six angles are smaller than `π/3` in size, the charge is
  zero.

**Sign convention.** A face counts with the sign of its outward normal: `+` at the far end of each
axis and `-` at the near end, with the plane orientations `(0,1)`, `(1,2)`, `(2,0)`. Therefore the
charge is positive when the Chern number of the slices grows with the third coordinate.

**Scope.** These are finite identities for any link field, for example the overlap phases of one
band of a free lattice model with nonzero overlaps (`linkOfStates`). A charged cube is not
identified with a Weyl point of a continuum model; that needs a condition on the mesh. Interacting
models are not covered.

**Credit.** H. B. Nielsen and M. Ninomiya, Nucl. Phys. B 185, 20 (1981), for the pairing of
chiralities; T. Fukui, Y. Hatsugai and H. Suzuki, J. Phys. Soc. Jpn. 74, 1674 (2005), for the
lattice field strength; T. DeGrand and D. Toussaint, Phys. Rev. D 22, 2478 (1980), for the charge of
a cube (volume and page numbers of the first and the third from memory). No novelty is claimed.
-/

set_option autoImplicit false

open scoped BigOperators

namespace SKEFTHawking.TopologicalBand

/-! ## The grid, the link field and the angles -/

/-- The finite periodic grid in three dimensions: a point of the two-dimensional grid and a
height. -/
abbrev Torus3 (N₀ N₁ N₂ : ℕ) : Type := Torus N₀ N₁ × ZMod N₂

/-- A `U(1)` link field: a phase on each of the three links that leave a point. -/
abbrev LinkField3 (N₀ N₁ N₂ : ℕ) : Type := Fin 3 → Torus3 N₀ N₁ N₂ → Circle

variable {N₀ N₁ N₂ : ℕ}

/-- The three unit lattice vectors. -/
def shiftVec3 : Fin 3 → Torus3 N₀ N₁ N₂
  | 0 => (shiftVec N₀ N₁ 0, 0)
  | 1 => (shiftVec N₀ N₁ 1, 0)
  | 2 => (0, 1)

/-- The product of the links around the square at `k` in the plane `(μ, ν)`, with the orientation of
`plaquette`: `U_μ(k) U_ν(k + μ) U_μ(k + ν)⁻¹ U_ν(k)⁻¹`. -/
noncomputable def plaquette3 (U : LinkField3 N₀ N₁ N₂) (μ ν : Fin 3) (k : Torus3 N₀ N₁ N₂) :
    Circle :=
  U μ k * U ν (k + shiftVec3 μ) * (U μ (k + shiftVec3 ν))⁻¹ * (U ν k)⁻¹

/-- The angle of a square, the principal argument of `plaquette3`, in `(-π, π]`. -/
noncomputable def plaquetteArg3 (U : LinkField3 N₀ N₁ N₂) (μ ν : Fin 3) (k : Torus3 N₀ N₁ N₂) :
    ℝ :=
  Complex.arg (plaquette3 U μ ν k : ℂ)

/-- The sum of the four oriented link arguments of a square, not reduced. -/
noncomputable def rawCurl3 (U : LinkField3 N₀ N₁ N₂) (μ ν : Fin 3) (k : Torus3 N₀ N₁ N₂) : ℝ :=
  Complex.arg (U μ k : ℂ) + Complex.arg (U ν (k + shiftVec3 μ) : ℂ) -
    Complex.arg (U μ (k + shiftVec3 ν) : ℂ) - Complex.arg (U ν k : ℂ)

/-- The number of full turns between `rawCurl3` and the angle of the square. -/
noncomputable def plaquetteBranch3 (U : LinkField3 N₀ N₁ N₂) (μ ν : Fin 3)
    (k : Torus3 N₀ N₁ N₂) : ℤ :=
  branchIndex (rawCurl3 U μ ν k)

/-- The angle is the unreduced sum minus full turns. -/
theorem plaquetteArg3_eq (U : LinkField3 N₀ N₁ N₂) (μ ν : Fin 3) (k : Torus3 N₀ N₁ N₂) :
    plaquetteArg3 U μ ν k =
      rawCurl3 U μ ν k - 2 * Real.pi * (plaquetteBranch3 U μ ν k : ℝ) := by
  have h : plaquetteArg3 U μ ν k = principal (rawCurl3 U μ ν k) := by
    unfold plaquetteArg3 plaquette3 rawCurl3
    simp only [Circle.coe_mul, Circle.coe_inv]
    exact arg_plaquette_eq_principal_rawCurl _ _ _ _ (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)
      (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)
  have hb := principal_add_branch (rawCurl3 U μ ν k)
  rw [h, plaquetteBranch3]
  linarith

/-! ## The charge of a cube -/

/-- **The flux out of the cube at `k`**: the sum over the three axes of the angle of the far face
minus the angle of the near face, with the plane orientations `(0,1)`, `(1,2)`, `(2,0)`. -/
noncomputable def cubeFlux (U : LinkField3 N₀ N₁ N₂) (k : Torus3 N₀ N₁ N₂) : ℝ :=
  (plaquetteArg3 U 0 1 (k + shiftVec3 2) - plaquetteArg3 U 0 1 k) +
    (plaquetteArg3 U 1 2 (k + shiftVec3 0) - plaquetteArg3 U 1 2 k) +
    (plaquetteArg3 U 2 0 (k + shiftVec3 1) - plaquetteArg3 U 2 0 k)

/-- **The charge of the cube at `k`**, in terms of the branch corrections of its faces. That it is
the flux over `2π` is `cubeFlux_eq_two_pi_mul_cubeCharge`. -/
noncomputable def cubeCharge (U : LinkField3 N₀ N₁ N₂) (k : Torus3 N₀ N₁ N₂) : ℤ :=
  -((plaquetteBranch3 U 0 1 (k + shiftVec3 2) - plaquetteBranch3 U 0 1 k) +
    (plaquetteBranch3 U 1 2 (k + shiftVec3 0) - plaquetteBranch3 U 1 2 k) +
    (plaquetteBranch3 U 2 0 (k + shiftVec3 1) - plaquetteBranch3 U 2 0 k))

/-- **The charge of a cube is an integer**: the flux out of a cube is `2π` times `cubeCharge`. The
unreduced sums of the six faces cancel, since each edge appears once in each direction. -/
theorem cubeFlux_eq_two_pi_mul_cubeCharge (U : LinkField3 N₀ N₁ N₂) (k : Torus3 N₀ N₁ N₂) :
    cubeFlux U k = 2 * Real.pi * (cubeCharge U k : ℝ) := by
  have h : (rawCurl3 U 0 1 (k + shiftVec3 2) - rawCurl3 U 0 1 k) +
      (rawCurl3 U 1 2 (k + shiftVec3 0) - rawCurl3 U 1 2 k) +
      (rawCurl3 U 2 0 (k + shiftVec3 1) - rawCurl3 U 2 0 k) = 0 := by
    unfold rawCurl3
    rw [add_right_comm k (shiftVec3 2) (shiftVec3 0), add_right_comm k (shiftVec3 2) (shiftVec3 1),
      add_right_comm k (shiftVec3 0) (shiftVec3 1)]
    ring
  simp only [cubeFlux, plaquetteArg3_eq, cubeCharge]
  push_cast
  linear_combination h

/-- **No charge in a cube with small angles.** If the six face angles are smaller than `π/3` in
size, the charge is zero. -/
theorem cubeCharge_eq_zero_of_small (U : LinkField3 N₀ N₁ N₂) (k : Torus3 N₀ N₁ N₂)
    (h01 : |plaquetteArg3 U 0 1 k| < Real.pi / 3)
    (h01' : |plaquetteArg3 U 0 1 (k + shiftVec3 2)| < Real.pi / 3)
    (h12 : |plaquetteArg3 U 1 2 k| < Real.pi / 3)
    (h12' : |plaquetteArg3 U 1 2 (k + shiftVec3 0)| < Real.pi / 3)
    (h20 : |plaquetteArg3 U 2 0 k| < Real.pi / 3)
    (h20' : |plaquetteArg3 U 2 0 (k + shiftVec3 1)| < Real.pi / 3) : cubeCharge U k = 0 := by
  have h := cubeFlux_eq_two_pi_mul_cubeCharge U k
  have hpi := Real.pi_pos
  rw [abs_lt] at h01 h01' h12 h12' h20 h20'
  unfold cubeFlux at h
  have h1 : (cubeCharge U k : ℝ) < 1 := by
    by_contra! hc
    nlinarith
  have h2 : -1 < (cubeCharge U k : ℝ) := by
    by_contra! hc
    nlinarith
  have h3 : cubeCharge U k < 1 := by exact_mod_cast h1
  have h4 : -1 < cubeCharge U k := by exact_mod_cast h2
  omega

/-! ## Gauge invariance -/

/-- A change of phases at the points: `U_μ(k) ↦ g(k)⁻¹ U_μ(k) g(k + μ)`. -/
noncomputable def gaugeTransform3 (g : Torus3 N₀ N₁ N₂ → Circle) (U : LinkField3 N₀ N₁ N₂) :
    LinkField3 N₀ N₁ N₂ :=
  fun μ k => (g k)⁻¹ * U μ k * g (k + shiftVec3 μ)

/-- The product around a square is gauge invariant. -/
theorem plaquette3_gaugeTransform3 (g : Torus3 N₀ N₁ N₂ → Circle) (U : LinkField3 N₀ N₁ N₂)
    (μ ν : Fin 3) (k : Torus3 N₀ N₁ N₂) :
    plaquette3 (gaugeTransform3 g U) μ ν k = plaquette3 U μ ν k := by
  have h (a b c d e f g' h' : Circle) : a⁻¹ * e * b * (b⁻¹ * f * c) * (d⁻¹ * g' * c)⁻¹ *
      (a⁻¹ * h' * d)⁻¹ = e * f * g'⁻¹ * h'⁻¹ := by
    refine Circle.coe_injective ?_
    have ha := Circle.coe_ne_zero a
    have hb := Circle.coe_ne_zero b
    have hc := Circle.coe_ne_zero c
    have hd := Circle.coe_ne_zero d
    have hg := Circle.coe_ne_zero g'
    have hh := Circle.coe_ne_zero h'
    simp only [Circle.coe_mul, Circle.coe_inv]
    field_simp
  unfold plaquette3 gaugeTransform3
  rw [add_right_comm k (shiftVec3 ν) (shiftVec3 μ)]
  exact h _ _ _ _ _ _ _ _

/-- **The charge of a cube is gauge invariant.** -/
theorem cubeCharge_gaugeInvariant (g : Torus3 N₀ N₁ N₂ → Circle) (U : LinkField3 N₀ N₁ N₂)
    (k : Torus3 N₀ N₁ N₂) : cubeCharge (gaugeTransform3 g U) k = cubeCharge U k := by
  have h1 := cubeFlux_eq_two_pi_mul_cubeCharge (gaugeTransform3 g U) k
  have h2 : cubeFlux (gaugeTransform3 g U) k = cubeFlux U k := by
    simp only [cubeFlux, plaquetteArg3, plaquette3_gaugeTransform3]
  rw [h2, cubeFlux_eq_two_pi_mul_cubeCharge] at h1
  exact_mod_cast (mul_left_cancel₀ (by positivity) h1).symm

/-! ## The charges add up to zero -/

section Sums

variable [NeZero N₀] [NeZero N₁] [NeZero N₂]

/-- **The charges of all cubes add up to zero**, for every link field. -/
theorem sum_cubeCharge_eq_zero (U : LinkField3 N₀ N₁ N₂) : ∑ k, cubeCharge U k = 0 := by
  have h (f : Torus3 N₀ N₁ N₂ → ℤ) (v : Torus3 N₀ N₁ N₂) : ∑ k, (f (k + v) - f k) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight v) f
  simp only [cubeCharge, Finset.sum_neg_distrib, Finset.sum_add_distrib, h, add_zero, neg_zero]

/-- **A positive cube has a negative partner.** -/
theorem exists_cubeCharge_neg (U : LinkField3 N₀ N₁ N₂) {k : Torus3 N₀ N₁ N₂}
    (hk : 0 < cubeCharge U k) : ∃ k', cubeCharge U k' < 0 := by
  by_contra! h
  have := Finset.sum_pos' (fun i _ => h i) ⟨k, Finset.mem_univ k, hk⟩
  rw [sum_cubeCharge_eq_zero] at this
  exact lt_irrefl _ this

/-- **A negative cube has a positive partner.** -/
theorem exists_cubeCharge_pos (U : LinkField3 N₀ N₁ N₂) {k : Torus3 N₀ N₁ N₂}
    (hk : cubeCharge U k < 0) : ∃ k', 0 < cubeCharge U k' := by
  by_contra! h
  have := Finset.sum_neg' (fun i _ => h i) ⟨k, Finset.mem_univ k, hk⟩
  rw [sum_cubeCharge_eq_zero] at this
  exact lt_irrefl _ this

end Sums

/-! ## Slices -/

/-- The link field on the two-dimensional slice at height `t`. -/
def slice (U : LinkField3 N₀ N₁ N₂) (t : ZMod N₂) : LinkField N₀ N₁ :=
  ![fun p => U 0 (p, t), fun p => U 1 (p, t)]

/-- The branch correction of a square in a slice is the one of the three-dimensional field. -/
theorem plaquetteBranch_slice (U : LinkField3 N₀ N₁ N₂) (t : ZMod N₂) (p : Torus N₀ N₁) :
    plaquetteBranch N₀ N₁ (slice U t) p = plaquetteBranch3 U 0 1 (p, t) := by
  have h0 : ((p, t) : Torus3 N₀ N₁ N₂) + shiftVec3 0 = (shift N₀ N₁ 0 p, t) := by
    simp [shiftVec3]
  have h1 : ((p, t) : Torus3 N₀ N₁ N₂) + shiftVec3 1 = (shift N₀ N₁ 1 p, t) := by
    simp [shiftVec3]
  rw [plaquetteBranch, plaquetteBranch3, rawCurl3, h0, h1]
  rfl

section Chern

variable [NeZero N₀] [NeZero N₁]

/-- **The jump of the Chern number between neighbouring slices is the charge between them.** The
charge is counted with outward orientation, so the upper slice has the plus sign. -/
theorem latticeChern_slice_succ_sub (U : LinkField3 N₀ N₁ N₂) (t : ZMod N₂) :
    latticeChern N₀ N₁ (slice U (t + 1)) - latticeChern N₀ N₁ (slice U t) =
      ∑ p : Torus N₀ N₁, cubeCharge U (p, t) := by
  have h2 (p : Torus N₀ N₁) : ((p, t) : Torus3 N₀ N₁ N₂) + shiftVec3 2 = (p, t + 1) := by
    simp [shiftVec3]
  have h (μ : Fin 2) (f : Torus N₀ N₁ → ℤ) : ∑ p, (f (p + shiftVec N₀ N₁ μ) - f p) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (shift N₀ N₁ μ) f
  have h0 : ∑ p : Torus N₀ N₁, (plaquetteBranch3 U 1 2 ((p, t) + shiftVec3 0) -
      plaquetteBranch3 U 1 2 (p, t)) = 0 := by
    simpa [shiftVec3] using h 0 fun p => plaquetteBranch3 U 1 2 (p, t)
  have h1 : ∑ p : Torus N₀ N₁, (plaquetteBranch3 U 2 0 ((p, t) + shiftVec3 1) -
      plaquetteBranch3 U 2 0 (p, t)) = 0 := by
    simpa [shiftVec3] using h 1 fun p => plaquetteBranch3 U 2 0 (p, t)
  simp only [latticeChern, plaquetteBranch_slice, cubeCharge, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, h0, h1, h2, Finset.sum_sub_distrib]
  ring

/-- **The difference of the Chern numbers of two slices is the sum of the charges between them.** -/
theorem latticeChern_slice_add_sub (U : LinkField3 N₀ N₁ N₂) (t : ZMod N₂) (n : ℕ) :
    latticeChern N₀ N₁ (slice U (t + n)) - latticeChern N₀ N₁ (slice U t) =
      ∑ i ∈ Finset.range n, ∑ p : Torus N₀ N₁, cubeCharge U (p, t + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← latticeChern_slice_succ_sub, Nat.cast_succ, ← add_assoc]
    ring

/-- **A jump of the Chern number forces a charged cube** between the two slices. -/
theorem exists_cubeCharge_ne_zero_of_latticeChern_ne (U : LinkField3 N₀ N₁ N₂) (t : ZMod N₂)
    (h : latticeChern N₀ N₁ (slice U (t + 1)) ≠ latticeChern N₀ N₁ (slice U t)) :
    ∃ p : Torus N₀ N₁, cubeCharge U (p, t) ≠ 0 := by
  by_contra! hc
  have := latticeChern_slice_succ_sub U t
  simp only [hc, Finset.sum_const_zero] at this
  exact h (sub_eq_zero.1 this)

end Chern

/-! ## Links from the states of a band -/

/-- The link field of the overlaps of states on the grid, `U_μ(k) = phase ⟨u(k), u(k + μ)⟩`. The
states need not be normalized, since a positive factor does not change a phase. Where an overlap is
zero the value is a convention, and statements about a band require nonzero overlaps. -/
noncomputable def linkOfStates {n : ℕ} (u : Torus3 N₀ N₁ N₂ → Fin n → ℂ) : LinkField3 N₀ N₁ N₂ :=
  fun μ k => phase (frameOverlap (u k) (u (k + shiftVec3 μ)))

/-- Other nonzero multiples of the states give a gauge transform of the same links. -/
theorem linkOfStates_smul {n : ℕ} {u : Torus3 N₀ N₁ N₂ → Fin n → ℂ}
    (hu : ∀ μ k, frameOverlap (u k) (u (k + shiftVec3 μ)) ≠ 0) {c : Torus3 N₀ N₁ N₂ → ℂ}
    (hc : ∀ k, c k ≠ 0) :
    linkOfStates (fun k i => c k * u k i) =
      gaugeTransform3 (fun k => phase (c k)) (linkOfStates u) := by
  funext μ k
  have hconj : phase ((starRingEnd ℂ) (c k)) = (phase (c k))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← phase_mul _ _ (by simpa using hc k) (hc k), mul_comm, Complex.mul_conj, phase,
      Complex.arg_ofReal_of_nonneg (Complex.normSq_nonneg _), Circle.exp_zero]
  change phase (frameOverlap (fun i => c k * u k i) fun i =>
    c (k + shiftVec3 μ) * u (k + shiftVec3 μ) i) = _
  rw [frameOverlap_smul_left, frameOverlap_smul_right,
    phase_mul _ _ (by simpa using hc k) (mul_ne_zero (hc _) (hu μ k)),
    phase_mul _ _ (hc _) (hu μ k), hconj, mul_comm (phase (c (k + shiftVec3 μ))), ← mul_assoc]
  rfl

end SKEFTHawking.TopologicalBand
