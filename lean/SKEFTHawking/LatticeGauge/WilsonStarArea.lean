import SKEFTHawking.LatticeGauge.StarLayerReveal
import SKEFTHawking.LatticeGauge.StarPotential
import SKEFTHawking.LatticeGauge.RevealPrefix

/-!
# Finite anisotropic Wilson area estimate from activated stars

The two outgoing vertical faces cost at most eight times the vertical coupling.
This gives a pinned reveal with three possible starting sites. Counting only
the first R - 2 steps after the start gives a uniform exponential estimate
when the activation probability is below one eighth. Width one uses the
height estimate. The horizontal coupling is arbitrary.
-/

open scoped Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory

noncomputable section

namespace SKEFTHawking.LatticeGauge.CoarseWilson.WilsonStarArea

open GaussianField (FinLatticeSites)
open StarBoundary
open StarLayerReveal (Sample)

variable {βv : ℝ} {L n R d : ℕ}

/-- Upper bound on each star activation probability. -/
def ρ (βv : ℝ) : ℝ := 1 - Real.exp (-(8 * βv))

theorem rho_nonneg (hv : 0 ≤ βv) : 0 ≤ ρ βv :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))

theorem starts_card : starts.card = 3 := by decide

theorem weight_bounds (hv : 0 ≤ βv) (H : Field L) (x : FinLatticeSites 3 L) (z : Field L) :
    starWeight βv x H z ∈ Set.Icc (-(8 * βv)) 0 :=
  StarPotential.score_bounds hv x H z

variable [NeZero L] [Fintype (LatticeLink 3 L)] (o : FinLatticeSites 3 L)

/-- Conditional reveal for the physical kernel, for every fixed background. -/
theorem pinned (i : Fin n) (H : Field L) (hv : 0 ≤ βv) (h1 : 1 ≤ d)
    (hd : d < R) (hR : 2 * R ≤ L) :
    let ν := layerKernel βv ((vertical o i.val (0, 0)).site 2) H
    ∀ᵐ z ∂ν, Nonempty (Reveal (Sample L) (condExpKernel ν (exterior o i.val R).val z)
      (link (vertical o i.val (0, 0))) starts (horizon o d n) d (fun _ ↦ True) (ρ βv)) :=
  StarLayerReveal.pinned o i H (by positivity : 0 ≤ 8 * βv) (weight_bounds hv H)
    le_rfl h1 hd hR _

/-- At the smaller threshold the original transmission interface applies at every depth. -/
def transmission (βh : ℝ) (hv : 0 ≤ βv) (ht : βv ≤ Real.log (16 / 15) / 8)
    (h1 : 1 ≤ d) (hd : d < R) (hR : 2 * R ≤ L) (hn : n ≤ L) :
    Transmission (Sample L) (gaugeLaw L βh βv) o R n d 1 :=
  StarLayerReveal.transmission o βh (by positivity : 0 ≤ 8 * βv) (weight_bounds hv)
    ((StarPotential.rate_le_sixteenth βv).mpr ht) h1 hd hR hn

/-- Full available depth, with no exceptional sites and no smallness requirement. -/
def prefixData (βh : ℝ) (hv : 0 ≤ βv) (hr : 2 ≤ R) (hR : 2 * R ≤ L) (hn : n ≤ L) :
    PrefixData (Sample L) (gaugeLaw L βh βv) o R n (R - 1) starts (ρ βv) where
  κ i := layerKernel βv ((vertical o i.val (0, 0)).site 2)
  markov _ := inferInstance
  resample := gaugeLaw_resamples o βh βv hn
  N := horizon o (R - 1) n
  reveal := ae_of_all _ fun H i ↦ pinned o i H hv (by omega) (by omega) hR

/-- Count the three possible starts once per layer. -/
theorem prefix_bound (βh : ℝ) (hv : 0 ≤ βv) (hr : 2 ≤ R) (hR : 2 * R ≤ L) (hn : n ≤ L) :
    |∫ H, loop o R n H ∂gaugeLaw L βh βv| ≤ (3 * ρ βv * (8 * ρ βv) ^ (R - 2)) ^ n := by
  have h := (prefixData o βh hv hr hR hn).bound (k := R - 2) hR hn (rho_nonneg hv)
    starts_spec.2 (by omega)
  simpa only [starts_card, Nat.cast_ofNat] using h

theorem subcritical (ht : βv < Real.log (8 / 7) / 8) : 8 * ρ βv < 1 := by
  unfold ρ
  linarith [(StarPotential.rate_lt_eighth βv).mpr ht]

/-- Explicit rate for all positive widths, including width one. -/
theorem area (βh : ℝ) (hv : 0 ≤ βv) (ht : βv < Real.log (8 / 7) / 8)
    (hr : 0 < R) (hR : 2 * R ≤ L) (hn : n ≤ L) :
    |∫ H, loop o R n H ∂gaugeLaw L βh βv| ≤ Real.exp (-prefixRate βv (ρ βv) * R * n) := by
  refine prefix_area_law (W := Sample L) βh hv hr hR hn (rho_nonneg hv) (subcritical ht) ?_
  exact fun h ↦ ⟨starts, by rw [starts_card]; decide, starts_spec.2, ⟨prefixData o βh hv h hR hn⟩⟩

/-- A single positive rate works for every finite lattice and horizontal coupling. -/
theorem uniform_area (hv : 0 ≤ βv) (ht : βv < Real.log (8 / 7) / 8) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L] [Fintype (LatticeLink 3 L)]
      (o : FinLatticeSites 3 L) (βh : ℝ) (R n : ℕ), 0 < R → 2 * R ≤ L → n ≤ L →
        |∫ H, loop o R n H ∂gaugeLaw L βh βv| ≤ Real.exp (-c * R * n) :=
  ⟨_, prefixRate_pos βv (subcritical ht), fun _ _ _ o βh _ _ ↦ area o βh hv ht⟩

/-- At zero vertical coupling the expectation vanishes for positive height. -/
theorem zero_vertical (βh : ℝ) (hr : 0 < R) (hR : 2 * R ≤ L) (hn : n ≤ L) (hp : 0 < n) :
    (∫ H, loop o R n H ∂gaugeLaw L βh 0) = 0 := by
  simpa [bias, zero_pow hp.ne'] using height_bound βh (le_refl (0 : ℝ)) o hr hR hn

/-- At zero height the loop retraces the same horizontal segment. -/
theorem zero_height (βh βv : ℝ) (R : ℕ) :
    (∫ H, loop o R 0 H ∂gaugeLaw L βh βv) = 1 := by
  have h (H : Field L) : loop o R 0 H = 1 := by
    simp [loop, WilsonSlab.rectangle, WilsonSlab.rail, WilsonSlab.readout,
      (across o 0 R H).property.2]
  simp [h]

end SKEFTHawking.LatticeGauge.CoarseWilson.WilsonStarArea
