module

public import SKEFTHawking.MagnetizedTorus.MaxwellAxis

/-!
# The homogeneous static Maxwell kernel on an axis-touching rectangle

The potential is `Aφ(r,z) = r² a(r,z)`. We use the original meridional energy with
weight `k/r` and planar Lebesgue measure. The trial and test profiles extend as C¹
functions across the axis and have zero trace on the other three sides of the box.
The kernel proof tests with the trial profile and recovers the potential by integration
along each radial line from the regular axis.
-/

namespace SKEFTHawking.MagnetizedTorus.MaxwellKernel

open MeasureTheory Set Filter

@[expose] public noncomputable section

abbrev Profile := MaxwellAxis.Field

/-- Open meridional box with the regular axis on its left boundary. -/
def box (R lo hi : ℝ) : Set (ℝ × ℝ) := Ioo 0 R ×ˢ Ioo lo hi

/-- Coordinate potential in the regular-axis gauge. -/
def potential (a : Profile) (p : ℝ × ℝ) : ℝ := MaxwellAxis.potential a p.1 p.2

/-- Radial derivative of the physical coordinate potential. -/
def gradR (a : Profile) (p : ℝ × ℝ) : ℝ := deriv (fun t ↦ potential a (t, p.2)) p.1

/-- Axial derivative of the physical coordinate potential. -/
def gradZ (a : Profile) (p : ℝ × ℝ) : ℝ := deriv (fun t ↦ potential a (p.1, t)) p.2

/-- Original polarized energy density, before integrating by parts. -/
def density (k a v : Profile) (p : ℝ × ℝ) : ℝ :=
  MaxwellAxis.original k a v p.1 p.2

/-- The meridional weak form uses the two-dimensional volume element dr dz. -/
def weakForm (R lo hi : ℝ) (k a v : Profile) : ℝ :=
  ∫ p in box R lo hi, density k a v p

/-- Homogeneous Dirichlet conditions on the three non-axis sides. At r=0 the factor r²
in the physical potential handles the gauge; the regular profile can be nonzero there. -/
structure Admissible (R lo hi : ℝ) (a : Profile) : Prop where
  smooth : ContDiff ℝ 1 (Function.uncurry a)
  outer : ∀ z ∈ Icc lo hi, a R z = 0
  caps : ∀ r ∈ Icc 0 R, a r lo = 0 ∧ a r hi = 0

/-- Orthogonality to all admissible tests with integrable pairing. -/
def WeakHomogeneous (R lo hi : ℝ) (k a : Profile) : Prop :=
  ∀ v, Admissible R lo hi v → IntegrableOn (density k a v) (box R lo hi) →
    weakForm R lo hi k a v = 0

private theorem potential_smooth {a : Profile} (ha : ContDiff ℝ 1 (Function.uncurry a)) :
    ContDiff ℝ 1 (potential a) := (contDiff_fst.pow 2).mul ha

private theorem radial_hasDerivAt {a : Profile} (ha : ContDiff ℝ 1 (Function.uncurry a))
    (p : ℝ × ℝ) : HasDerivAt (fun t ↦ potential a (t, p.2))
      (fderiv ℝ (potential a) p (1, 0)) p.1 := by
  have h := ((potential_smooth ha).differentiable (by decide) p).hasFDerivAt
  have ht : HasDerivAt (fun t : ℝ ↦ (t, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact h.comp_hasDerivAt p.1 ht

private theorem axial_hasDerivAt {a : Profile} (ha : ContDiff ℝ 1 (Function.uncurry a))
    (p : ℝ × ℝ) : HasDerivAt (fun t ↦ potential a (p.1, t))
      (fderiv ℝ (potential a) p (0, 1)) p.2 := by
  have h := ((potential_smooth ha).differentiable (by decide) p).hasFDerivAt
  have ht : HasDerivAt (fun t : ℝ ↦ (p.1, t)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact h.comp_hasDerivAt p.2 ht

private theorem diagonal_continuousOn {R lo hi : ℝ} {k a : Profile}
    (hk : ContinuousOn (Function.uncurry k) (box R lo hi))
    (ha : ContDiff ℝ 1 (Function.uncurry a)) : ContinuousOn (density k a a) (box R lo hi) := by
  have hD := (potential_smooth ha).continuous_fderiv (by decide)
  have hr : Continuous (gradR a) := (hD.clm_apply (continuous_const (y := ((1, 0) : ℝ × ℝ)))).congr
    (fun p ↦ (radial_hasDerivAt ha p).deriv.symm)
  have hz : Continuous (gradZ a) := (hD.clm_apply (continuous_const (y := ((0, 1) : ℝ × ℝ)))).congr
    (fun p ↦ (axial_hasDerivAt ha p).deriv.symm)
  exact (hk.div continuous_fst.continuousOn (fun p hp ↦ hp.1.1.ne')).mul
    ((hr.mul hr).add (hz.mul hz)).continuousOn

/-- A uniform lower bound on the metric coefficient gives a lower bound relative to
the flat Maxwell energy on the very same domain. This comparison is on the original form. -/
theorem reference_energy_lower_bound {R lo hi κ : ℝ} {k a : Profile}
    (hκ : ∀ p ∈ box R lo hi, κ ≤ k p.1 p.2)
    (hflat : IntegrableOn (density (fun _ _ ↦ 1) a a) (box R lo hi))
    (hfin : IntegrableOn (density k a a) (box R lo hi)) :
    κ * weakForm R lo hi (fun _ _ ↦ 1) a a ≤ weakForm R lo hi k a a := by
  unfold weakForm
  rw [← integral_const_mul]
  apply integral_mono_ae (hflat.const_mul κ) hfin
  filter_upwards [ae_restrict_mem (μ := volume)
    (isOpen_Ioo.prod isOpen_Ioo : IsOpen (box R lo hi)).measurableSet] with p hp
  unfold density MaxwellAxis.original
  rw [← mul_assoc, ← mul_div_assoc, mul_one]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hκ p hp) hp.1.1.le)
    (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

/-- In the smooth finite-energy Dirichlet class, self-testing the homogeneous weak equation
forces the regular profile to vanish throughout the open box. Positivity of k is pointwise;
a uniform ellipticity bound and a Hilbert-space inverse are unnecessary for this kernel. -/
theorem weak_kernel {R lo hi : ℝ} {k a : Profile}
    (hk : ContinuousOn (Function.uncurry k) (box R lo hi))
    (hpos : ∀ p ∈ box R lo hi, 0 < k p.1 p.2)
    (ha : Admissible R lo hi a) (hfin : IntegrableOn (density k a a) (box R lo hi))
    (hweak : WeakHomogeneous R lo hi k a) :
    ∀ p ∈ box R lo hi, a p.1 p.2 = 0 := by
  have hopen : IsOpen (box R lo hi) := isOpen_Ioo.prod isOpen_Ioo
  have hn : 0 ≤ᵐ[volume.restrict (box R lo hi)] density k a a := by
    filter_upwards [ae_restrict_mem (μ := volume) hopen.measurableSet] with p hp
    exact mul_nonneg (div_nonneg (hpos p hp).le hp.1.1.le)
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have hae := (integral_eq_zero_iff_of_nonneg_ae hn hfin).mp (hweak a ha hfin)
  have he := Measure.eqOn_open_of_ae_eq hae hopen (diagonal_continuousOn hk ha.smooth)
    continuousOn_const
  have hrad (p : ℝ × ℝ) (hp : p ∈ box R lo hi) : gradR a p = 0 := by
    have h := he hp
    change k p.1 p.2 / p.1 * (gradR a p * gradR a p + gradZ a p * gradZ a p) = 0 at h
    have hs := (mul_eq_zero.mp h).resolve_left (div_pos (hpos p hp) hp.1.1).ne'
    nlinarith [sq_nonneg (gradZ a p), sq_nonneg (gradR a p)]
  rintro ⟨r, z⟩ hp
  have hcont : Continuous (fun t : ℝ ↦ potential a (t, z)) :=
    (potential_smooth ha.smooth).continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨s, hs, heq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ potential a (t, z))
    (fun t ↦ gradR a (t, z)) hp.1.1 hcont.continuousOn (fun t _ ↦ by
      have h := radial_hasDerivAt ha.smooth (t, z)
      exact h.differentiableAt.hasDerivAt)
  rw [hrad (s, z) ⟨⟨hs.1, hs.2.trans hp.1.2⟩, hp.2⟩] at heq
  simp only [potential, MaxwellAxis.potential, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] at heq
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp heq.symm).resolve_right hp.1.1.ne')).resolve_left
    (pow_ne_zero 2 hp.1.1.ne')

/-- The smooth Dirichlet kernel for the physical coefficient N²/B. -/
theorem metric_weak_kernel {R lo hi : ℝ} {N B a : Profile}
    (hN : ContinuousOn (Function.uncurry N) (box R lo hi))
    (hB : ContinuousOn (Function.uncurry B) (box R lo hi))
    (hlapse : ∀ p ∈ box R lo hi, 0 < N p.1 p.2)
    (hmetric : ∀ p ∈ box R lo hi, 0 < B p.1 p.2)
    (ha : Admissible R lo hi a)
    (hfin : IntegrableOn (density (MaxwellAxis.metricWeight N B) a a) (box R lo hi))
    (hweak : WeakHomogeneous R lo hi (MaxwellAxis.metricWeight N B) a) :
    ∀ p ∈ box R lo hi, a p.1 p.2 = 0 :=
  weak_kernel (k := MaxwellAxis.metricWeight N B) ((hN.pow 2).div hB (fun p hp ↦ (hmetric p hp).ne'))
    (fun p hp ↦ div_pos (pow_pos (hlapse p hp) 2) (hmetric p hp)) ha hfin hweak

end
end SKEFTHawking.MagnetizedTorus.MaxwellKernel
