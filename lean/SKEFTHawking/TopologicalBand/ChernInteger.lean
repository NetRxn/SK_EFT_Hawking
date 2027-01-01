import SKEFTHawking.TopologicalBand.HaldanePhaseDiagram

/-!
# The Chern number of a gapped two-band field is an integer

Let `d : ℝ² → ℝ³` be a `C²` field without zeros whose values on opposite edges of the chart
`[0, 2π]²` agree, for instance a `2π`-periodic field. The Hamiltonian is `d · σ`, and
`continuumPauliChern d` is the normalized integral of the occupied-band curvature. This file proves
that it is an integer.

The proof compares the integral with the lattice number of Fukui, Hatsugai and Suzuki.

* `exists_grid_cells_in_cap`: on a fine grid each cell is mapped into a small spherical cap.
* `sum_gridTriangleArea_eq`: if each cell is mapped into an open hemisphere, the spherical triangles
  on the cell corners add up to the area of the image. The differences are fluxes through the cell
  edges, and these cancel because opposite edges of the chart agree.
* `continuumPauliChern_eq_latticeChern`: on every sufficiently fine grid the lattice number equals
  the continuum number.
* `exists_int_eq_continuumPauliChern`: the continuum number is an integer.

## Scope

Two bands, two momenta and `C²` regularity. The grid size depends on the field and no explicit size
is given. The statements are standard (D. J. Thouless et al., Phys. Rev. Lett. 49 (1982) 405;
T. Fukui, Y. Hatsugai, H. Suzuki, J. Phys. Soc. Jpn. 74 (2005) 1674), and no novelty is claimed.
-/

namespace SKEFTHawking.TopologicalBand

open Matrix MeasureTheory Set SKEFTHawking.Topological

noncomputable section

/-! ## The grid -/

/-- The point `(2π i / n, 2π j / n)` of the chart. -/
def gridPoint (n i j : ℕ) : ℝ × ℝ := (2 * Real.pi / n * i, 2 * Real.pi / n * j)

/-- The closed square cell with lower left corner `gridPoint n i j` and side `2π / n`. -/
def gridCell (n i j : ℕ) : Set (ℝ × ℝ) := Icc (gridPoint n i j) (gridPoint n (i + 1) (j + 1))

/-- The samples of a field at the `n²` points of the grid, indexed by the finite torus. -/
def gridField (d : ℝ × ℝ → Fin 3 → ℝ) (n : ℕ) (k : Torus n n) : Fin 3 → ℝ :=
  d (gridPoint n k.1.val k.2.val)

private theorem gridPoint_mem_cell (n i j : ℕ) {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    gridPoint n (i + a) (j + b) ∈ gridCell n i j := by
  have hw : 0 ≤ 2 * Real.pi / n := by positivity
  have ha' : (a : ℝ) ≤ 1 := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ 1 := by exact_mod_cast hb
  have hmono {x y : ℝ} (h : x ≤ y) : 2 * Real.pi / n * x ≤ 2 * Real.pi / n * y :=
    mul_le_mul_of_nonneg_left h hw
  refine ⟨Prod.le_def.mpr ⟨hmono ?_, hmono ?_⟩, Prod.le_def.mpr ⟨hmono ?_, hmono ?_⟩⟩ <;>
    push_cast <;> linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]

private theorem grid_end {n : ℕ} (hn : 0 < n) : 2 * Real.pi / n * n = 2 * Real.pi :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')

private theorem one_sub_dot {a b : Fin 3 → ℝ} (ha : dNormSq a = 1) (hb : dNormSq b = 1) :
    1 - a ⬝ᵥ b = ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2) / 2 := by
  simp only [dNormSq] at ha hb
  simp only [dotProduct, Fin.sum_univ_three]
  linear_combination (-(1 : ℝ) / 2) * ha - (1 / 2) * hb

/-- **Fine grid.** Let `f` be a continuous field of unit vectors. For every `ε > 0` there is an
`n₀` such that on each grid with `n ≥ n₀` the values of `f` at any two points of one cell have
scalar product larger than `1 - ε`. So each cell is mapped into the cap of angular radius
`arccos (1 - ε)` about any of its values. -/
theorem exists_grid_cells_in_cap {f : ℝ × ℝ → Fin 3 → ℝ} (hf : Continuous f)
    (hu : ∀ p, dNormSq (f p) = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i < n, ∀ j < n, ∀ z ∈ gridCell n i j, ∀ w ∈ gridCell n i j,
      1 - ε < f z ⬝ᵥ f w := by
  have hK : IsCompact (Icc ((0 : ℝ), (0 : ℝ)) (2 * Real.pi, 2 * Real.pi)) := isCompact_Icc
  have hη : 0 < min 1 (ε / 2) := lt_min one_pos (half_pos hε)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hf.continuousOn) _ hη
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * Real.pi / δ)
  refine ⟨n₀, fun n hn i hi j hj z hz w hw ↦ ?_⟩
  have hn0 : 0 < n := (Nat.zero_le i).trans_lt hi
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hstep : 2 * Real.pi / n < δ := by
    have h := (div_lt_iff₀ hδ).mp (hn₀.trans_le (Nat.cast_le.mpr hn))
    rwa [div_lt_iff₀ hnR, mul_comm δ]
  have hs0 : 0 ≤ 2 * Real.pi / n := by positivity
  have hcoord {m : ℕ} (hm : m < n) : 0 ≤ 2 * Real.pi / n * m ∧
      2 * Real.pi / n * ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.pi := by
    refine ⟨by positivity, ?_⟩
    calc 2 * Real.pi / n * ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.pi / n * n :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hs0
      _ = 2 * Real.pi := grid_end hn0
  have hsub {z : ℝ × ℝ} (hz : z ∈ gridCell n i j) :
      z ∈ Icc ((0 : ℝ), (0 : ℝ)) (2 * Real.pi, 2 * Real.pi) :=
    ⟨Prod.le_def.mpr ⟨(hcoord hi).1.trans hz.1.1, (hcoord hj).1.trans hz.1.2⟩,
      Prod.le_def.mpr ⟨hz.2.1.trans (hcoord hi).2, hz.2.2.trans (hcoord hj).2⟩⟩
  have hside (m : ℕ) : 2 * Real.pi / n * ((m + 1 : ℕ) : ℝ) =
      2 * Real.pi / n * m + 2 * Real.pi / n := by push_cast; ring
  have hdist : dist z w < δ := by
    have h1 := hz.1.1; have h2 := hz.1.2; have h3 := hz.2.1; have h4 := hz.2.2
    have h5 := hw.1.1; have h6 := hw.1.2; have h7 := hw.2.1; have h8 := hw.2.2
    simp only [gridPoint, hside] at h1 h2 h3 h4 h5 h6 h7 h8
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hfd := hd z (hsub hz) w (hsub hw) hdist
  have hsq (i : Fin 3) : (f z i - f w i) ^ 2 < ε / 2 := by
    have h1 : |f z i - f w i| < min 1 (ε / 2) := (dist_le_pi_dist (f z) (f w) i).trans_lt hfd
    have h2 := lt_min_iff.mp h1
    rw [← sq_abs]
    nlinarith [abs_nonneg (f z i - f w i)]
  have := one_sub_dot (hu z) (hu w)
  linarith [hsq 0, hsq 1, hsq 2]

/-! ## Area of the image from the cell corners -/

private theorem flux_congr {f : ℝ × ℝ → Fin 3 → ℝ} {p q p' q' : ℝ × ℝ}
    (h : ∀ t : ℝ, f (p + t • (q - p)) = f (p' + t • (q' - p'))) :
    occupiedSphereEdgeFlux f p q = occupiedSphereEdgeFlux f p' q' := by
  have h0 : f p = f p' := by simpa using h 0
  have h1 : f q = f q' := by simpa using h 1
  have he : hemisphereEdgeHomotopy f p q (f p) (f q) =
      hemisphereEdgeHomotopy f p' q' (f p') (f q') := by
    funext τ t
    change sphereHemisphereHomotopy (f (p + t • (q - p))) _ τ =
      sphereHemisphereHomotopy (f (p' + t • (q' - p'))) _ τ
    rw [h t, h0, h1]
  unfold occupiedSphereEdgeFlux sphereTriangleEdgeFlux
  rw [he]

/-- The area of the two spherical triangles on the corners of a cell, both oriented
counterclockwise and sharing the rising diagonal. -/
def gridTriangleArea (f : ℝ × ℝ → Fin 3 → ℝ) (n i j : ℕ) : ℝ :=
  orientedAffineTriangleArea (f (gridPoint n i j)) (f (gridPoint n (i + 1) j))
      (f (gridPoint n (i + 1) (j + 1))) +
    orientedAffineTriangleArea (f (gridPoint n i j)) (f (gridPoint n (i + 1) (j + 1)))
      (f (gridPoint n i (j + 1)))

/-- **The corner triangles add up to the area of the image.** Let `f` be a `C²` field of unit
vectors that agrees on opposite edges of the chart, and let every cell of the grid be mapped into
an open hemisphere. Then the triangle areas of all cells add up to the integral of the area density
of `f`. -/
theorem sum_gridTriangleArea_eq {f : ℝ × ℝ → Fin 3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hu : ∀ p, dNormSq (f p) = 1) (hx : ∀ r, f (2 * Real.pi, r) = f (0, r))
    (hy : ∀ r, f (r, 2 * Real.pi) = f (r, 0)) {n : ℕ} (hn : 0 < n)
    (hcap : ∀ i < n, ∀ j < n, ∃ u : Fin 3 → ℝ, ∀ z ∈ gridCell n i j, 0 < u ⬝ᵥ f z) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, gridTriangleArea f n i j =
      ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi,
        cartesianSphereDensity f (x, y) := by
  let w : ℝ := 2 * Real.pi / n
  have hw : 0 ≤ w := by positivity
  let H (i j : ℕ) := occupiedSphereEdgeFlux f (gridPoint n i j) (gridPoint n (i + 1) j)
  let V (i j : ℕ) := occupiedSphereEdgeFlux f (gridPoint n i j) (gridPoint n i (j + 1))
  let C (i j : ℕ) := ∫ x in w * i..w * (i + 1 : ℕ), ∫ y in w * j..w * (j + 1 : ℕ),
    cartesianSphereDensity f (x, y)
  have hsucc (m : ℕ) : w * ((m + 1 : ℕ) : ℝ) = w * m + w := by push_cast; ring
  have hcell (i) (hi : i ∈ Finset.range n) (j) (hj : j ∈ Finset.range n) :
      gridTriangleArea f n i j = C i j + ((H i j - H i (j + 1)) + (V (i + 1) j - V i j)) := by
    obtain ⟨u, hpos⟩ := hcap i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    have h := occupiedCell_area_sub_cartesianArea f (w * i) (w * j) w w u hf hu hw hw (by
      intro z hz
      refine hpos z ?_
      simpa only [gridCell, gridPoint, w, hsucc] using hz)
    simp only [← hsucc] at h
    change gridTriangleArea f n i j - C i j = H i j + V (i + 1) j - H i (j + 1) - V i j at h
    linarith
  have hH (i : ℕ) : H i n = H i 0 := by
    refine flux_congr fun t ↦ ?_
    simp only [gridPoint, grid_end hn, Nat.cast_zero, mul_zero, Prod.mk_sub_mk, sub_self,
      Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, hy]
  have hV (j : ℕ) : V n j = V 0 j := by
    refine flux_congr fun t ↦ ?_
    simp only [gridPoint, grid_end hn, Nat.cast_zero, mul_zero, Prod.mk_sub_mk, sub_self,
      Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, hx]
  have hHsum : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (H i j - H i (j + 1)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [Finset.sum_range_sub', hH, sub_self]
  have hVsum : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (V (i + 1) j - V i j) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Finset.sum_range_sub (fun i ↦ V i j), hV, sub_self]
  rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl (hcell i hi)]
  simp only [Finset.sum_add_distrib]
  rw [hHsum, hVsum, add_zero, add_zero]
  have h := sum_rectangular_grid_integral (fun x y ↦ cartesianSphereDensity f (x, y))
    (continuous_cartesianSphereDensity hf) (fun m ↦ w * m) (fun m ↦ w * m) n n
  simpa only [w, grid_end hn, Nat.cast_zero, mul_zero] using h

/-! ## The occupied field -/

private theorem contDiff_occupied {d : ℝ × ℝ → Fin 3 → ℝ} (hd : ContDiff ℝ 2 d)
    (hg : ∀ p, d p ≠ 0) : ContDiff ℝ 2 fun p ↦ occupiedBlochVector (d p) := by
  have he : (fun p ↦ occupiedBlochVector (d p)) = fun p ↦ sphereNormalize (-d p) := by
    funext p i
    simp [sphereNormalize, occupiedBlochVector, dNormSq, smul_eq_mul]
  rw [he]
  exact contDiff_iff_contDiffAt.mpr fun p ↦
    contDiffAt_sphereNormalize hd.neg.contDiffAt (neg_ne_zero.mpr (hg p))

/-- The continuum Chern number is the area of the image of the occupied unit vector
`-d / ‖d‖`, with sign and multiplicity, divided by the area `4π` of the sphere. -/
theorem continuumPauliChern_eq_sphereArea {d : ℝ × ℝ → Fin 3 → ℝ} (hd : ContDiff ℝ 2 d)
    (hg : ∀ p, d p ≠ 0) :
    continuumPauliChern d = (4 * Real.pi)⁻¹ *
      ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi,
        cartesianSphereDensity (fun p ↦ occupiedBlochVector (d p)) (x, y) := by
  have hp : 0 ≤ 2 * Real.pi := by positivity
  have hf := contDiff_occupied hd hg
  have hdom : IntegrableOn (cartesianSphereDensity fun p ↦ occupiedBlochVector (d p))
      (Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi)) (volume.prod volume) :=
    ((continuous_cartesianSphereDensity hf).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp_rw [intervalIntegral.integral_of_le hp]
  rw [← setIntegral_prod _ hdom]
  have h := occupiedPauli_integral_coordinate_identity (hd.of_le one_le_two) fun p _ ↦ hg p
  unfold continuumPauliChern
  rw [← h]
  congr 1
  refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun p _ ↦ ?_
  exact (cartesianSphereDensity_occupied_eq (d := d)
    (hf.differentiable two_ne_zero).differentiableAt).symm

/-! ## Comparison with the lattice number -/

private theorem branch_of_dot_pos {a b c d : Fin 3 → ℝ} (hab : 0 < a ⬝ᵥ b) (hbc : 0 < b ⬝ᵥ c)
    (hca : 0 < c ⬝ᵥ a) (hcd : 0 < c ⬝ᵥ d) (hda : 0 < d ⬝ᵥ a) (hac : 0 < a ⬝ᵥ c) :
    complexPhaseBranchAccepts (sphereTriangleTrace a b c) (sphereTriangleTrace a c d) = true := by
  have hre {x y z : Fin 3 → ℝ} (h1 : 0 < x ⬝ᵥ y) (h2 : 0 < y ⬝ᵥ z) (h3 : 0 < z ⬝ᵥ x) :
      0 < (sphereTriangleTrace x y z).re := by
    have h := congrArg Complex.re (four_mul_trace_sphereProjector_triangle x y z)
    have hl : (4 * (sphereProjector x * sphereProjector y * sphereProjector z).trace).re =
        4 * (sphereTriangleTrace x y z).re := by simp [sphereTriangleTrace]
    rw [hl] at h
    simp only [vanVleckNumber, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at h
    linarith
  exact phaseBranchAccepts_of_positive_real _ _ (hre hab hbc hca) (hre hac hcd hda)

/-- The samples at the torus sites `(i, j)` are the values at the grid points, also for `i = n` or
`j = n`, if the field agrees on opposite edges of the chart. -/
theorem gridField_natCast {d : ℝ × ℝ → Fin 3 → ℝ} (hx : ∀ r, d (2 * Real.pi, r) = d (0, r))
    (hy : ∀ r, d (r, 2 * Real.pi) = d (r, 0)) {n : ℕ} (hn : 0 < n) {i j : ℕ} (hi : i ≤ n)
    (hj : j ≤ n) : gridField d n ((i : ZMod n), (j : ZMod n)) = d (gridPoint n i j) := by
  simp only [gridField, ZMod.val_natCast, gridPoint]
  rcases hi.eq_or_lt with rfl | hi <;> rcases hj.eq_or_lt with h | hj
  · subst h
    simp only [Nat.mod_self, Nat.cast_zero, mul_zero, grid_end hn, hx, hy]
  · simp only [Nat.mod_self, Nat.cast_zero, mul_zero, grid_end hn, hx, Nat.mod_eq_of_lt hj]
  · subst h
    simp only [Nat.mod_self, Nat.cast_zero, mul_zero, grid_end hn, hy, Nat.mod_eq_of_lt hi]
  · simp only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

private theorem finEquiv_eq_natCast {n : ℕ} [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = ((i.val : ℕ) : ZMod n) := by
  have h : (ZMod.finEquiv n i).val = i.val := by
    cases n with
    | zero => exact i.elim0
    | succ n => rfl
  rw [← h, ZMod.natCast_zmod_val]

private theorem sum_torus {n : ℕ} [NeZero n] (A : Torus n n → ℝ) :
    ∑ k, A k = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, A ((i : ZMod n), (j : ZMod n)) := by
  let e : Fin n × Fin n ≃ Torus n n :=
    Equiv.prodCongr (ZMod.finEquiv n).toEquiv (ZMod.finEquiv n).toEquiv
  rw [← Equiv.sum_comp e A, Fintype.sum_prod_type]
  have h (i j : Fin n) : A (e (i, j)) = A (((i.val : ℕ) : ZMod n), ((j.val : ℕ) : ZMod n)) := by
    rw [← finEquiv_eq_natCast, ← finEquiv_eq_natCast]
    rfl
  refine (Finset.sum_congr rfl fun i _ ↦ (Finset.sum_congr rfl fun j _ ↦ h i j).trans
    (Fin.sum_univ_eq_sum_range (fun j ↦ A (((i.val : ℕ) : ZMod n), (j : ZMod n))) n)).trans ?_
  exact Fin.sum_univ_eq_sum_range
    (fun i ↦ ∑ j ∈ Finset.range n, A ((i : ZMod n), (j : ZMod n))) n

/-- **The lattice number of a fine grid is the continuum number.** Let `d` be a `C²` field without
zeros that agrees on opposite edges of the chart. On every sufficiently fine grid the samples of `d`
have a lower-band frame with nonzero link overlaps, and the lattice Chern number of every such frame
equals the continuum Chern number of `d`. -/
theorem continuumPauliChern_eq_latticeChern {d : ℝ × ℝ → Fin 3 → ℝ} (hd : ContDiff ℝ 2 d)
    (hg : ∀ p, d p ≠ 0) (hx : ∀ r, d (2 * Real.pi, r) = d (0, r))
    (hy : ∀ r, d (r, 2 * Real.pi) = d (r, 0)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      (∃ F : BlochLowerBandFrame n n, F.dField = gridField d n) ∧
        ∀ F : BlochLowerBandFrame n n, F.dField = gridField d n →
          continuumPauliChern d = (blochLatticeChern F.toAdmissibleBandFrame : ℝ) := by
  let f : ℝ × ℝ → Fin 3 → ℝ := fun p ↦ occupiedBlochVector (d p)
  have hf : ContDiff ℝ 2 f := contDiff_occupied hd hg
  have hu (p) : dNormSq (f p) = 1 := dNormSq_occupiedBlochVector (hg p)
  obtain ⟨n₀, hn₀⟩ := exists_grid_cells_in_cap hf.continuous hu one_pos
  refine ⟨n₀, fun n hn _ ↦ ?_⟩
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hdot {i j : ℕ} (hi : i < n) (hj : j < n) {z w : ℝ × ℝ} (hz : z ∈ gridCell n i j)
      (hw : w ∈ gridCell n i j) : 0 < f z ⬝ᵥ f w := by
    simpa using hn₀ n hn i hi j hj z hz w hw
  have hk (k : Torus n n) : k = ((k.1.val : ZMod n), (k.2.val : ZMod n)) := by simp
  have corner (k : Torus n n) {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
      occupiedBlochVector (gridField d n (k + ((a : ZMod n), (b : ZMod n)))) =
        f (gridPoint n (k.1.val + a) (k.2.val + b)) := by
    have h1 := ZMod.val_lt k.1
    have h2 := ZMod.val_lt k.2
    conv_lhs => rw [hk k, Prod.mk_add_mk, ← Nat.cast_add, ← Nat.cast_add]
    rw [gridField_natCast hx hy hn0 (by omega) (by omega)]
  have c00 (k : Torus n n) : occupiedBlochVector (gridField d n k) =
      f (gridPoint n k.1.val k.2.val) := rfl
  have c10 (k : Torus n n) : occupiedBlochVector (gridField d n (shift n n 0 k)) =
      f (gridPoint n (k.1.val + 1) k.2.val) := by
    simpa [shiftVec] using corner k (a := 1) (b := 0) le_rfl zero_le_one
  have c01 (k : Torus n n) : occupiedBlochVector (gridField d n (shift n n 1 k)) =
      f (gridPoint n k.1.val (k.2.val + 1)) := by
    simpa [shiftVec] using corner k (a := 0) (b := 1) zero_le_one le_rfl
  have c11 (k : Torus n n) :
      occupiedBlochVector (gridField d n (shift n n 1 (shift n n 0 k))) =
        f (gridPoint n (k.1.val + 1) (k.2.val + 1)) := by
    simpa [shiftVec, add_assoc] using corner k (a := 1) (b := 1) le_rfl le_rfl
  have m00 (i j) : gridPoint n i j ∈ gridCell n i j :=
    gridPoint_mem_cell n i j (a := 0) (b := 0) zero_le_one zero_le_one
  have m10 (i j) : gridPoint n (i + 1) j ∈ gridCell n i j :=
    gridPoint_mem_cell n i j (a := 1) (b := 0) le_rfl zero_le_one
  have m01 (i j) : gridPoint n i (j + 1) ∈ gridCell n i j :=
    gridPoint_mem_cell n i j (a := 0) (b := 1) zero_le_one le_rfl
  have m11 (i j) : gridPoint n (i + 1) (j + 1) ∈ gridCell n i j :=
    gridPoint_mem_cell n i j (a := 1) (b := 1) le_rfl le_rfl
  constructor
  · refine exists_frame_of_projector_overlaps _ (fun k ↦ hg _) fun μ k ↦ ?_
    rw [← sphereProjector_occupiedBlochVector, ← sphereProjector_occupiedBlochVector,
      trace_sphereProjector_pair, Complex.ofReal_re]
    have h : 0 < occupiedBlochVector (gridField d n k) ⬝ᵥ
        occupiedBlochVector (gridField d n (shift n n μ k)) := by
      fin_cases μ
      · exact (c10 k) ▸ hdot (ZMod.val_lt k.1) (ZMod.val_lt k.2) (m00 _ _) (m10 _ _)
      · exact (c01 k) ▸ hdot (ZMod.val_lt k.1) (ZMod.val_lt k.2) (m00 _ _) (m01 _ _)
    linarith
  · intro F hF
    have hArea := sum_sampledOccupiedPlaquetteArea_eq_four_pi_mul_chern F fun k ↦ by
      have h {z w} := hdot (ZMod.val_lt k.1) (ZMod.val_lt k.2) (z := z) (w := w)
      simp only [sampledOccupiedVector, hF, c10 k, c01 k, c11 k, c00 k]
      exact ⟨f (gridPoint n k.1.val k.2.val), h (m00 _ _) (m00 _ _), h (m00 _ _) (m10 _ _),
        h (m00 _ _) (m11 _ _), h (m00 _ _) (m01 _ _),
        branch_of_dot_pos (h (m00 _ _) (m10 _ _)) (h (m10 _ _) (m11 _ _))
          (h (m11 _ _) (m00 _ _)) (h (m11 _ _) (m01 _ _)) (h (m01 _ _) (m00 _ _))
          (h (m00 _ _) (m11 _ _))⟩
    have hT (k : Torus n n) : sampledOccupiedPlaquetteArea F k =
        gridTriangleArea f n k.1.val k.2.val := by
      simp only [sampledOccupiedPlaquetteArea, sampledOccupiedVector, hF, c10 k, c01 k, c11 k,
        c00 k, gridTriangleArea]
    have hsum : ∑ k, sampledOccupiedPlaquetteArea F k =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, gridTriangleArea f n i j := by
      simp_rw [hT]
      rw [sum_torus]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
    rw [hsum, sum_gridTriangleArea_eq hf hu (fun r ↦ congrArg occupiedBlochVector (hx r))
      (fun r ↦ congrArg occupiedBlochVector (hy r)) hn0
      fun i hi j hj ↦ ⟨f (gridPoint n i j), fun z hz ↦ hdot hi hj (m00 i j) hz⟩] at hArea
    rw [continuumPauliChern_eq_sphereArea hd hg, hArea]
    exact inv_mul_cancel_left₀ (by positivity) _

/-! ## Integrality -/

/-- **Integrality under edge matching.** The Chern number of a `C²` field without zeros is an
integer if the field agrees on opposite edges of the chart `[0, 2π]²`. The edge condition cancels
the fluxes through the outer edges; the derivatives need not match there. -/
theorem exists_int_eq_continuumPauliChern_of_edges {d : ℝ × ℝ → Fin 3 → ℝ} (hd : ContDiff ℝ 2 d)
    (hg : ∀ p, d p ≠ 0) (hx : ∀ r, d (2 * Real.pi, r) = d (0, r))
    (hy : ∀ r, d (r, 2 * Real.pi) = d (r, 0)) : ∃ n : ℤ, continuumPauliChern d = n := by
  obtain ⟨n₀, h⟩ := continuumPauliChern_eq_latticeChern hd hg hx hy
  obtain ⟨⟨F, hF⟩, hC⟩ := h (n₀ + 1) (Nat.le_succ n₀)
  exact ⟨_, hC F hF⟩

/-- **The Chern number of a gapped two-band field is an integer**, for every `C²` field
`d : ℝ² → ℝ³` without zeros that is `2π`-periodic in both momenta. -/
theorem exists_int_eq_continuumPauliChern {d : ℝ × ℝ → Fin 3 → ℝ} (hd : ContDiff ℝ 2 d)
    (hg : ∀ p, d p ≠ 0) (hx : ∀ x y, d (x + 2 * Real.pi, y) = d (x, y))
    (hy : ∀ x y, d (x, y + 2 * Real.pi) = d (x, y)) : ∃ n : ℤ, continuumPauliChern d = n :=
  exists_int_eq_continuumPauliChern_of_edges hd hg (fun r ↦ by simpa using hx 0 r)
    (fun r ↦ by simpa using hy r 0)

/-- The hypotheses hold for a field with a nonzero number: the Haldane field at mass one is `C²`,
has no zero and is periodic, and its number is `-1`. -/
example : ContDiff ℝ 2 (GrapheneBand.haldaneD 1 1 (Real.pi / 2) 1) ∧
    (∀ p, GrapheneBand.haldaneD 1 1 (Real.pi / 2) 1 p ≠ 0) ∧
    (∀ x y, GrapheneBand.haldaneD 1 1 (Real.pi / 2) 1 (x + 2 * Real.pi, y) =
      GrapheneBand.haldaneD 1 1 (Real.pi / 2) 1 (x, y)) ∧
    (∀ x y, GrapheneBand.haldaneD 1 1 (Real.pi / 2) 1 (x, y + 2 * Real.pi) =
      GrapheneBand.haldaneD 1 1 (Real.pi / 2) 1 (x, y)) ∧
    continuumPauliChern (GrapheneBand.haldaneD 1 1 (Real.pi / 2) 1) = -1 := by
  exact ⟨(contDiff_haldane_chart_field 1).of_le le_top, haldaneD_one_ne_zero,
    fun x y ↦ by simpa using haldaneD_add_periods 1 (x, y) 1 0,
    fun x y ↦ by simpa using haldaneD_add_periods 1 (x, y) 0 1, haldanePauliChern_one⟩

/-- The field `(x (2π - x), 0, 1)` agrees on opposite edges of the chart, but its `x`-derivative
does not: the first component has the slope `2π` at `x = 0` and `-2π` at `x = 2π`. -/
private def bumpField (p : ℝ × ℝ) : Fin 3 → ℝ := ![p.1 * (2 * Real.pi - p.1), 0, 1]

/-- The edge version covers fields that are not periodic in the derivatives: `bumpField` is `C²`,
has no zero and equal values on opposite edges, its slopes at the two edges are `2π` and `-2π`, and
its number is an integer by the theorem. (The field does not depend on `y`, so the density and the
number vanish; this is not proved here.) -/
example : (∃ n : ℤ, continuumPauliChern bumpField = n) ∧
    (∀ y, deriv (fun x ↦ bumpField (x, y) 0) 0 = 2 * Real.pi) ∧
    (∀ y, deriv (fun x ↦ bumpField (x, y) 0) (2 * Real.pi) = -(2 * Real.pi)) := by
  have hd (a : ℝ) :
      HasDerivAt (fun x : ℝ ↦ x * (2 * Real.pi - x)) (1 * (2 * Real.pi - a) + a * (-1)) a :=
    (hasDerivAt_id a).mul ((hasDerivAt_id a).const_sub _)
  refine ⟨exists_int_eq_continuumPauliChern_of_edges ?_ (fun p h ↦ ?_) (fun r ↦ ?_) fun r ↦ rfl,
    fun y ↦ (hd 0).deriv.trans (by ring), fun y ↦ (hd _).deriv.trans (by ring)⟩
  · refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    exacts [contDiff_fst.mul (contDiff_const.sub contDiff_fst), contDiff_const, contDiff_const]
  · simpa [bumpField] using congrFun h 2
  · simp [bumpField]

end

end SKEFTHawking.TopologicalBand
