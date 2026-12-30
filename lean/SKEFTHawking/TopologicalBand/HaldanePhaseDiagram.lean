import SKEFTHawking.TopologicalBand.HaldaneChernComparison

/-!
# The continuum Haldane phase diagram

The occupied-band Pauli integral is invariant along a smooth gapped path
whose opposite momentum edges agree. A transverse rotation keeps the
interpolation away from zero even for opposite signs of the hopping.
The remaining gap conditions are exactly the two Dirac masses. We use
the certified continuum values at masses one and six to fix the signs.
This calculation does not classify the invariant of a fixed lattice mesh.
-/

namespace SKEFTHawking.TopologicalBand

open Filter Matrix MeasureTheory Set SKEFTHawking.GrapheneBand SKEFTHawking.Topological
open scoped Topology

noncomputable section

private abbrev Plane := ℝ × ℝ
private abbrev Chart := ℝ × Plane
private abbrev Vector3 := Fin 3 → ℝ
private abbrev L := 2 * Real.pi

/-- Occupied Pauli integral over a full increasing momentum chart. -/
def continuumPauliChern (d : ℝ × ℝ → Fin 3 → ℝ) : ℝ :=
  -((4 * Real.pi)⁻¹) * ∫ p in Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi),
    sphereAreaDensity (d p) (fun i => deriv (fun x => d (x,p.2) i) p.1)
      (fun i => deriv (fun y => d (p.1,y) i) p.2) / Real.sqrt (dNormSq (d p)) ^ 3

private def spatialDensity (f : Chart → Vector3) (q : Chart) : ℝ :=
  sphereAreaDensity (f q) (fderiv ℝ f q (0,1,0)) (fderiv ℝ f q (0,0,1))

private theorem spatialDensity_slice {f : Chart → Vector3} {t : ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f (t,p)) :
    spatialDensity f (t,p) = cartesianSphereDensity (fun q : Plane => f (t,q)) p := by
  have hi := (hasFDerivAt_const (𝕜 := ℝ) t p).prodMk (hasFDerivAt_id p)
  have h := hf.hasFDerivAt.comp p hi
  change HasFDerivAt (fun q : Plane => f (t,q)) _ p at h
  simp only [spatialDensity, cartesianSphereDensity, h.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, _root_.zero_apply, ContinuousLinearMap.id_apply]

private def fluxAcrossX (f : Chart → Vector3) (q : Chart) : ℝ :=
  sphereAreaDensity (f q) (fderiv ℝ f q (1,0,0)) (fderiv ℝ f q (0,0,1))

private def fluxAcrossY (f : Chart → Vector3) (q : Chart) : ℝ :=
  sphereAreaDensity (f q) (fderiv ℝ f q (1,0,0)) (fderiv ℝ f q (0,1,0))

private theorem periodic_area (f : Chart → Vector3)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, ContDiffAt ℝ 2 f (t,p))
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, ∀ᶠ q in 𝓝 (t,p), dNormSq (f q) = 1)
    (hx : ∀ s r, f (s,L,r) = f (s,0,r))
    (hy : ∀ s r, f (s,r,L) = f (s,r,0)) :
    (∫ p in Ioc (0 : ℝ) L ×ˢ Ioc 0 L, cartesianSphereDensity (fun q => f (0,q)) p) =
    (∫ p in Ioc (0 : ℝ) L ×ˢ Ioc 0 L, cartesianSphereDensity (fun q => f (1,q)) p) := by
  have hd (t) (ht : t ∈ Icc (0 : ℝ) 1) (p) := (hs t ht p).differentiableAt (by norm_num)
  have fx (t) (ht : t ∈ Icc (0 : ℝ) 1) (y) :
      fluxAcrossX f (t,L,y) = fluxAcrossX f (t,0,y) := by
    have hr := sphereDensityInDirections_second_edge (hd t ht (L,y))
    have hl := sphereDensityInDirections_second_edge (hd t ht (0,y))
    change fluxAcrossX _ _ = _ at hr hl
    rw [hr, hl, show (fun s r => f (s,L,r)) = fun s r => f (s,0,r) from
      funext fun s => funext (hx s)]
  have fy (t) (ht : t ∈ Icc (0 : ℝ) 1) (x) :
      fluxAcrossY f (t,x,L) = fluxAcrossY f (t,x,0) := by
    have hr := sphereDensityInDirections_first_edge (hd t ht (x,L))
    have hl := sphereDensityInDirections_first_edge (hd t ht (x,0))
    change fluxAcrossY _ _ = _ at hr hl
    rw [hr, hl, show (fun s r => f (s,r,L)) = fun s r => f (s,r,0) from
      funext fun s => funext (hy s)]
  have hL : 0 ≤ L := Real.two_pi_pos.le
  have changeArea :
      (∫ y in (0 : ℝ)..L, ∫ x in (0 : ℝ)..L, spatialDensity f (1,x,y) - spatialDensity f (0,x,y)) =
      ∫ t in (0 : ℝ)..1, ((∫ y in (0 : ℝ)..L, fluxAcrossX f (t,L,y) - fluxAcrossX f (t,0,y)) -
        ∫ x in (0 : ℝ)..L, fluxAcrossY f (t,x,L) - fluxAcrossY f (t,x,0)) :=
    integral_smooth_spherePatch_change zero_le_one hL hL f
      (fun q hq => hs _ hq.1 _) (fun q hq => hu _ hq.1 _)
  let A (t : ℝ) := cartesianSphereDensity (fun q => f (t,q))
  have ac (t) (ht : t ∈ Icc (0 : ℝ) 1) : Continuous (A t) := by
    apply continuous_cartesianSphereDensity
    exact contDiff_iff_contDiffAt.mpr fun p =>
      (hs t ht p).comp p (contDiffAt_const.prodMk contDiffAt_id)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let S := Ioc (0 : ℝ) L
  have hi (g : Plane → ℝ) (hg : Continuous g) :
      IntegrableOn g (S ×ˢ S) (volume.prod volume) :=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  change (∫ p in S ×ˢ S, A 0 p) = ∫ p in S ×ˢ S, A 1 p
  symm
  apply sub_eq_zero.mp
  rw [Measure.volume_eq_prod ℝ ℝ, ← integral_sub (hi _ (ac 1 h1)) (hi _ (ac 0 h0)),
    ← setIntegral_prod_swap S S (fun p => A 1 p - A 0 p),
    setIntegral_prod _ (hi (fun z => A 1 z.swap - A 0 z.swap)
      (((ac 1 h1).sub (ac 0 h0)).comp continuous_swap))]
  simp_rw [Prod.swap_prod_mk, S, ← intervalIntegral.integral_of_le hL]
  simp_rw [spatialDensity_slice (hd 1 h1 _), spatialDensity_slice (hd 0 h0 _)] at changeArea
  refine changeArea.trans ?_
  trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    simp only [fx t ht, fy t ht, sub_self, intervalIntegral.integral_zero]
  · exact intervalIntegral.integral_zero

/-- A smooth path of gapped Pauli fields preserves the occupied integral
if opposite chart edges agree throughout the deformation. -/
theorem continuumPauliChern_homotopy (d : ℝ × ℝ × ℝ → Fin 3 → ℝ)
    (hs : ContDiff ℝ 2 d)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, d (t,p) ≠ 0)
    (hx : ∀ s r, d (s,2 * Real.pi,r) = d (s,0,r))
    (hy : ∀ s r, d (s,r,2 * Real.pi) = d (s,r,0)) :
    continuumPauliChern (fun p => d (0,p)) = continuumPauliChern (fun p => d (1,p)) := by
  let f := fun q => occupiedBlochVector (d q)
  have hf : f = fun q => sphereNormalize (-d q) := by
    funext q i
    simp [f, sphereNormalize, occupiedBlochVector, dNormSq, smul_eq_mul]
  have reg (t) (ht : t ∈ Icc (0 : ℝ) 1) (p) : ContDiffAt ℝ 2 f (t,p) := by
    rw [hf]
    exact contDiffAt_sphereNormalize hs.neg.contDiffAt (neg_ne_zero.mpr (hg t ht p))
  have hu (t) (ht : t ∈ Icc (0 : ℝ) 1) (p) : ∀ᶠ q in 𝓝 (t,p), dNormSq (f q) = 1 :=
    (hs.continuous.continuousAt.eventually_ne (hg t ht p)).mono
      fun _ h => dNormSq_occupiedBlochVector h
  have eqn (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      continuumPauliChern (fun p => d (t,p)) =
        (4 * Real.pi)⁻¹ * ∫ p in Ioc (0 : ℝ) L ×ˢ Ioc 0 L,
          cartesianSphereDensity (fun q => f (t,q)) p := by
    have hi : ContDiff ℝ 1 (fun p => d (t,p)) :=
      (hs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp (contDiff_const.prodMk contDiff_id)
    have he (p) : cartesianSphereDensity (fun q => f (t,q)) p =
        occupiedAreaDensity (fun q => d (t,q)) p :=
      cartesianSphereDensity_occupied_eq
        (((reg t ht p).comp p (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
          (by norm_num))
    simp_rw [he]
    exact (occupiedPauli_integral_coordinate_identity hi (fun p _ => hg t ht p)).symm
  rw [eqn 0 ⟨le_rfl, zero_le_one⟩, eqn 1 ⟨zero_le_one, le_rfl⟩]
  exact congrArg _ (periodic_area f reg hu (fun s r => congrArg occupiedBlochVector (hx s r))
    (fun s r => congrArg occupiedBlochVector (hy s r)))

/-- Antipodal reversal changes the sign of the oriented Pauli integral. -/
theorem continuumPauliChern_neg (d : ℝ × ℝ → Fin 3 → ℝ) :
    continuumPauliChern (fun p => -d p) = -continuumPauliChern d := by
  have hn (v a b : Vector3) :
      sphereAreaDensity (-v) (-a) (-b) = -sphereAreaDensity v a b := by
    simp [sphereAreaDensity, dotProduct, cross_apply, Fin.sum_univ_three]
    ring
  have hs (v : Vector3) : dNormSq (-v) = dNormSq v := by simp [dNormSq]
  unfold continuumPauliChern
  simp only [Pi.neg_apply, deriv.fun_neg, hs]
  simp only [← Pi.neg_def, hn]
  simp only [neg_div, integral_neg, mul_neg]

/-! ## The gap and the two Dirac orbits -/

private def seed := haldaneD 1 1 (Real.pi / 2) 0

private theorem from_seed (t u φ m : ℝ) (p : Plane) :
    haldaneD t u φ m p =
      ![t * seed p 0, t * seed p 1, m + u * Real.sin φ * seed p 2] := by
  ext i
  fin_cases i <;> simp [seed, haldaneD, Real.sin_pi_div_two]
  ring

private theorem translate (t u φ m : ℝ) (p : Plane) (i j : ℤ) :
    haldaneD t u φ m (p.1 + i * L, p.2 + j * L) = haldaneD t u φ m p := by
  have h : seed (p.1 + i * L, p.2 + j * L) = seed p := haldaneD_add_periods 0 p i j
  rw [from_seed, from_seed t u φ m p, h]

private theorem smooth_field (t u φ m : ℝ) : ContDiff ℝ 2 (haldaneD t u φ m) := by
  have h (i) : ContDiff ℝ 2 (fun p => seed p i) :=
    contDiff_pi.mp ((contDiff_haldane_chart_field 0).of_le le_top) i
  apply contDiff_pi.mpr
  intro i
  simp_rw [from_seed]
  fin_cases i
  · exact contDiff_const.mul (h 0)
  · exact contDiff_const.mul (h 1)
  · exact contDiff_const.add (contDiff_const.mul (h 2))

private theorem at_dirac (p : Plane) (hp : structureFactor p = 0) :
    (∀ t u φ m, haldaneD t u φ m p 2 = m - 3 * Real.sqrt 3 * u * Real.sin φ) ∨
    (∀ t u φ m, haldaneD t u φ m p 2 = m + 3 * Real.sqrt 3 * u * Real.sin φ) := by
  rcases (structureFactor_eq_zero_iff_orbit p).mp hp with
    ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  · left
    intro t u φ m
    have he : p = (diracK.1 + i * L, diracK.2 + j * L) := by
      ext <;> simp [diracK, L, hi, hj, mul_comm]
    rw [he, translate, haldaneD_diracK]
    rfl
  · right
    intro t u φ m
    have he : p = (diracK'.1 + i * L, diracK'.2 + j * L) := by
      ext <;> simp [diracK', L, hi, hj, mul_comm]
    rw [he, translate, haldaneD_diracK']
    rfl

/-- For nonzero hopping the continuum is gapped exactly when both
Dirac masses are nonzero. -/
theorem haldaneD_gap_iff {t : ℝ} (ht : t ≠ 0) (u φ m : ℝ) :
    (∀ p, haldaneD t u φ m p ≠ 0) ↔
      m - 3 * Real.sqrt 3 * u * Real.sin φ ≠ 0 ∧
      m + 3 * Real.sqrt 3 * u * Real.sin φ ≠ 0 := by
  constructor
  · intro hg
    constructor
    · intro he
      apply hg diracK
      rw [haldaneD_diracK, he]
      ext i
      fin_cases i <;> rfl
    · intro he
      apply hg diracK'
      rw [haldaneD_diracK', he]
      ext i
      fin_cases i <;> rfl
  · rintro ⟨hK,hK'⟩ p he
    have hx : t * (structureFactor p).re = 0 := congrFun he 0
    have hy : -(t * (structureFactor p).im) = 0 := congrFun he 1
    have hp : structureFactor p = 0 :=
      Complex.ext ((mul_eq_zero.mp hx).resolve_left ht)
        ((mul_eq_zero.mp (neg_eq_zero.mp hy)).resolve_left ht)
    have hz : haldaneD t u φ m p 2 = 0 := congrFun he 2
    rcases at_dirac p hp with h | h
    · exact hK ((h t u φ m).symm.trans hz)
    · exact hK' ((h t u φ m).symm.trans hz)

/-! ## Connecting fields with the same two mass signs -/

/-- A quarter turn of the transverse part of the seed. -/
private def transverse (p : Plane) : Vector3 := ![-seed p 1, seed p 0, 0]

private def path (d e : Plane → Vector3) (q : Chart) : Vector3 :=
  (1 - q.1) • d q.2 + q.1 • e q.2 + (q.1 * (1 - q.1)) • transverse q.2

private theorem smooth_path {d e : Plane → Vector3}
    (hd : ContDiff ℝ 2 d) (he : ContDiff ℝ 2 e) : ContDiff ℝ 2 (path d e) := by
  have hv : ContDiff ℝ 2 transverse := by
    have h (i) : ContDiff ℝ 2 (fun p => seed p i) :=
      contDiff_pi.mp ((contDiff_haldane_chart_field 0).of_le le_top) i
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact (h 1).neg
    · exact h 0
    · exact contDiff_const
  have hs : ContDiff ℝ 2 (fun q : Chart => 1 - q.1) := contDiff_const.sub contDiff_fst
  exact ((hs.smul (hd.comp contDiff_snd)).add (contDiff_fst.smul (he.comp contDiff_snd))).add
    ((contDiff_fst.mul hs).smul (hv.comp contDiff_snd))

private theorem path_translate (t u φ m w v ψ n s : ℝ) (p : Plane) (i j : ℤ) :
    path (haldaneD t u φ m) (haldaneD w v ψ n) (s,p.1 + i * L,p.2 + j * L) =
    path (haldaneD t u φ m) (haldaneD w v ψ n) (s,p) := by
  simp only [path, transverse, seed, translate]

private theorem mix_ne {s a b : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hab : 0 < a * b) :
    (1 - s) * a + s * b ≠ 0 := by
  rcases eq_or_lt_of_le hs.1 with hz | hpos
  · rw [← hz, sub_zero, one_mul, zero_mul, add_zero]
    exact left_ne_zero_of_mul hab.ne'
  have h := mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg a)
  intro he
  nlinarith [mul_pos hpos hab, congrArg (fun x => x * a) he]

/-- The transverse rotation keeps the first two coordinates from vanishing
simultaneously away from the Dirac orbits, even for hoppings of opposite sign. -/
private theorem transverse_zero {s t w x y : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ≠ 0) (hw : w ≠ 0)
    (hx : ((1 - s) * t + s * w) * x + s * (1 - s) * y = 0)
    (hy : s * (1 - s) * x - ((1 - s) * t + s * w) * y = 0) : x = 0 ∧ y = 0 := by
  let a := (1 - s) * t + s * w
  let b := s * (1 - s)
  have hp : 0 < a ^ 2 + b ^ 2 := by
    rcases eq_or_lt_of_le hs.1 with h | hlo
    · simpa [a, b, ← h] using sq_pos_of_ne_zero ht
    rcases eq_or_lt_of_le hs.2 with h | hhi
    · simpa [a, b, h] using sq_pos_of_ne_zero hw
    exact add_pos_of_nonneg_of_pos (sq_nonneg a)
      (sq_pos_of_pos (mul_pos hlo (sub_pos.mpr hhi)))
  change a * x + b * y = 0 at hx
  change b * x - a * y = 0 at hy
  constructor
  · apply mul_left_cancel₀ hp.ne'
    linear_combination a * hx + b * hy
  · apply mul_left_cancel₀ hp.ne'
    linear_combination b * hx - a * hy

private theorem path_gap {t u φ m w v ψ n : ℝ} (ht : t ≠ 0) (hw : w ≠ 0)
    (hk : 0 < (m - 3 * Real.sqrt 3 * u * Real.sin φ) * (n - 3 * Real.sqrt 3 * v * Real.sin ψ))
    (hk' : 0 < (m + 3 * Real.sqrt 3 * u * Real.sin φ) * (n + 3 * Real.sqrt 3 * v * Real.sin ψ))
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (p : Plane) :
    path (haldaneD t u φ m) (haldaneD w v ψ n) (s,p) ≠ 0 := by
  intro he
  have hxy : structureFactor p = 0 := by
    have hx := congrFun he 0
    have hy := congrFun he 1
    simp [path, transverse, seed, haldaneD, smul_eq_mul] at hx hy
    have h := transverse_zero (x := (structureFactor p).re) (y := (structureFactor p).im)
      hs ht hw (by linear_combination hx) (by linear_combination hy)
    exact Complex.ext h.1 h.2
  have hz := congrFun he 2
  simp [path, transverse, smul_eq_mul] at hz
  rcases at_dirac p hxy with h | h
  · simp_rw [h] at hz
    exact mix_ne hs hk hz
  · simp_rw [h] at hz
    exact mix_ne hs hk' hz

/-- The occupied integral depends only on the signs of the two Dirac masses.
The interpolating path need not itself be a Haldane Hamiltonian. -/
theorem haldaneChern_eq_of_mass_signs {t u φ m w v ψ n : ℝ} (ht : t ≠ 0) (hw : w ≠ 0)
    (hk : 0 < (m - 3 * Real.sqrt 3 * u * Real.sin φ) * (n - 3 * Real.sqrt 3 * v * Real.sin ψ))
    (hk' : 0 < (m + 3 * Real.sqrt 3 * u * Real.sin φ) * (n + 3 * Real.sqrt 3 * v * Real.sin ψ)) :
    continuumPauliChern (haldaneD t u φ m) = continuumPauliChern (haldaneD w v ψ n) := by
  have hx (s r : ℝ) :
      path (haldaneD t u φ m) (haldaneD w v ψ n) (s,L,r) =
      path (haldaneD t u φ m) (haldaneD w v ψ n) (s,0,r) := by
    simpa using path_translate t u φ m w v ψ n s (0,r) 1 0
  have hy (s r : ℝ) :
      path (haldaneD t u φ m) (haldaneD w v ψ n) (s,r,L) =
      path (haldaneD t u φ m) (haldaneD w v ψ n) (s,r,0) := by
    simpa using path_translate t u φ m w v ψ n s (r,0) 0 1
  have hp := continuumPauliChern_homotopy _
    (smooth_path (smooth_field t u φ m) (smooth_field w v ψ n))
    (path_gap ht hw hk hk') hx hy
  simpa [path] using hp

private theorem negative_anchor (n : ℝ) :
    continuumPauliChern (haldaneD (-1) (-1) (Real.pi / 2) (-n)) = -haldanePauliChern n := by
  have he : haldaneD (-1) (-1) (Real.pi / 2) (-n) =
      fun p => -haldaneD 1 1 (Real.pi / 2) n p := by
    ext p i
    fin_cases i <;> simp [haldaneD]
    ring
  rw [he, continuumPauliChern_neg]
  rfl

/-! ## The four gapped chambers -/

private theorem critical_bounds :
    1 < 3 * Real.sqrt 3 ∧ 3 * Real.sqrt 3 < 6 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 3]

/-- Full continuum classification in the occupied convention. The two signs
are in the order K, K′. No hopping-sign restriction beyond nonvanishing is needed. -/
theorem haldaneChern_phase_diagram {t u φ m : ℝ} (ht : t ≠ 0)
    (hg : ∀ p, haldaneD t u φ m p ≠ 0) :
    continuumPauliChern (haldaneD t u φ m) =
      (Real.sign (m - 3 * Real.sqrt 3 * u * Real.sin φ) -
        Real.sign (m + 3 * Real.sqrt 3 * u * Real.sin φ)) / 2 := by
  obtain ⟨hk, hk'⟩ := (haldaneD_gap_iff ht u φ m).mp hg
  obtain ⟨h1,h6⟩ := critical_bounds
  have one : continuumPauliChern (haldaneD 1 1 (Real.pi / 2) 1) = -1 := haldanePauliChern_one
  have six : continuumPauliChern (haldaneD 1 1 (Real.pi / 2) 6) = 0 := haldanePauliChern_six
  rcases lt_or_gt_of_ne hk with h | h <;> rcases lt_or_gt_of_ne hk' with h' | h'
  · rw [Real.sign_of_neg h, Real.sign_of_neg h']
    refine (haldaneChern_eq_of_mass_signs (w := -1) (v := -1) (ψ := Real.pi / 2) (n := -6)
      ht (by norm_num) (mul_pos_of_neg_of_neg h ?_) (mul_pos_of_neg_of_neg h' ?_)).trans ?_
    · rw [Real.sin_pi_div_two]; linarith
    · rw [Real.sin_pi_div_two]; linarith
    · rw [negative_anchor, haldanePauliChern_six]; norm_num
  · rw [Real.sign_of_neg h, Real.sign_of_pos h']
    refine (haldaneChern_eq_of_mass_signs (w := 1) (v := 1) (ψ := Real.pi / 2) (n := 1)
      ht one_ne_zero (mul_pos_of_neg_of_neg h ?_) (mul_pos h' ?_)).trans ?_
    · rw [Real.sin_pi_div_two]; linarith
    · rw [Real.sin_pi_div_two]; linarith
    · rw [one]; norm_num
  · rw [Real.sign_of_pos h, Real.sign_of_neg h']
    refine (haldaneChern_eq_of_mass_signs (w := -1) (v := -1) (ψ := Real.pi / 2) (n := -1)
      ht (by norm_num) (mul_pos h ?_) (mul_pos_of_neg_of_neg h' ?_)).trans ?_
    · rw [Real.sin_pi_div_two]; linarith
    · rw [Real.sin_pi_div_two]; linarith
    · rw [negative_anchor, haldanePauliChern_one]; norm_num
  · rw [Real.sign_of_pos h, Real.sign_of_pos h']
    refine (haldaneChern_eq_of_mass_signs (w := 1) (v := 1) (ψ := Real.pi / 2) (n := 6)
      ht one_ne_zero (mul_pos h ?_) (mul_pos h' ?_)).trans ?_
    · rw [Real.sin_pi_div_two]; linarith
    · rw [Real.sin_pi_div_two]; linarith
    · rw [six]; norm_num

/-- Mass inversion is necessary and sufficient for a nonzero continuum invariant.
The corresponding statement for a fixed mesh can fail. -/
theorem haldaneChern_ne_zero_iff {t u φ m : ℝ} (ht : t ≠ 0)
    (hg : ∀ p, haldaneD t u φ m p ≠ 0) :
    continuumPauliChern (haldaneD t u φ m) ≠ 0 ↔ |m| < |3 * Real.sqrt 3 * u * Real.sin φ| := by
  rw [haldaneChern_phase_diagram ht hg, ← haldane_mass_inversion_iff t,
    haldaneD_diracK, haldaneD_diracK']
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  obtain ⟨hk, hk'⟩ := (haldaneD_gap_iff ht u φ m).mp hg
  rcases lt_or_gt_of_ne hk with h | h <;> rcases lt_or_gt_of_ne hk' with h' | h'
  · norm_num [Real.sign_of_neg h, Real.sign_of_neg h',
      not_lt_of_ge (mul_pos_of_neg_of_neg h h').le]
  · norm_num [Real.sign_of_neg h, Real.sign_of_pos h', mul_neg_of_neg_of_pos h h']
  · norm_num [Real.sign_of_pos h, Real.sign_of_neg h', mul_neg_of_pos_of_neg h h']
  · norm_num [Real.sign_of_pos h, Real.sign_of_pos h', not_lt_of_ge (mul_pos h h').le]

/-- The entire open topological window on the real mass axis. -/
theorem haldanePauliChern_of_abs_lt {m : ℝ} (hm : |m| < 3 * Real.sqrt 3) :
    haldanePauliChern m = -1 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hm
  have hk := sub_neg.mpr hr
  have hk' : 0 < m + 3 * Real.sqrt 3 := by linarith
  have hg : ∀ p, haldaneD 1 1 (Real.pi / 2) m p ≠ 0 := by
    rw [haldaneD_gap_iff one_ne_zero, Real.sin_pi_div_two, mul_one, mul_one]
    exact ⟨hk.ne, hk'.ne'⟩
  change continuumPauliChern (haldaneD 1 1 (Real.pi / 2) m) = -1
  rw [haldaneChern_phase_diagram one_ne_zero hg, Real.sin_pi_div_two, mul_one, mul_one,
    Real.sign_of_neg hk, Real.sign_of_pos hk']
  norm_num

/-- The two exterior open intervals on the real mass axis. -/
theorem haldanePauliChern_of_lt_abs {m : ℝ} (hm : 3 * Real.sqrt 3 < |m|) :
    haldanePauliChern m = 0 := by
  have hp : 0 < 3 * Real.sqrt 3 := by positivity
  have hg : ∀ p, haldaneD 1 1 (Real.pi / 2) m p ≠ 0 := by
    rw [haldaneD_gap_iff one_ne_zero, Real.sin_pi_div_two, mul_one, mul_one]
    rcases lt_abs.mp hm with h | h <;> constructor <;> linarith
  change continuumPauliChern (haldaneD 1 1 (Real.pi / 2) m) = 0
  by_contra h
  have hi := (haldaneChern_ne_zero_iff one_ne_zero hg).mp h
  rw [Real.sin_pi_div_two, mul_one, mul_one, abs_of_pos hp] at hi
  exact hi.asymm hm

end

end SKEFTHawking.TopologicalBand
