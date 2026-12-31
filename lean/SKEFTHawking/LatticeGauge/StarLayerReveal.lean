import SKEFTHawking.LatticeGauge.CoarseWilsonExchange
import SKEFTHawking.LatticeGauge.StarBoundary
import SKEFTHawking.LatticeGauge.StarCoupling

/-!
# Pinned reveals for the anisotropic Wilson layer kernel

Group the two vertical faces based at each site into a single activation trial.
A uniform bound on their joint log weight controls all joint mark probabilities.
For sufficiently small activation rate this gives transmission with no bad sites.
All statements concern finite periodic lattices.
-/

open scoped Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory
open SKEFTHawking.ADW.FiniteGrassmannDiracBerezin (su2Haar)

noncomputable section

namespace SKEFTHawking.LatticeGauge.CoarseWilson.StarLayerReveal

open GaussianField (FinLatticeSites)
open StarBoundary StarCoupling

variable {L n R d : ℕ} [NeZero L] [Fintype (LatticeLink 3 L)] {βv B ρ : ℝ}

/-- A replica field and one activation bit per anchor. -/
abbrev Sample (L : ℕ) := Field L × (FinLatticeSites 3 L → Bool)

/-- Only anchors in the selected time slice contribute to the Gibbs tilt. -/
def stars (t : ZMod L) (H : Field L) (hB : 0 ≤ B)
    (bound : ∀ x z, starWeight βv x H z ∈ Set.Icc (-B) 0) :
    Stars (FinLatticeSites 3 L) (Field L) where
  B := B
  nonneg := hB
  V x z := if x 2 = t then starWeight βv x H z else 0
  measurable x := by
    by_cases h : x 2 = t
    · simp only [h, ↓reduceIte]
      have hc : Continuous (splice H) := by
        apply continuous_pi
        intro l
        simp only [splice]
        split <;> fun_prop
      have hch : Continuous FiniteRarity.chord :=
        ADW.QuaternionSU2Sphere.sphereHomeomorphSU2.symm.continuous.dist continuous_const
      apply Continuous.measurable
      simp only [starWeight, FiniteRarity.trace_deficit, plaquetteHolonomy]
      fun_prop
    · simp only [h, ↓reduceIte]
      exact measurable_const
  lower x z := by split <;> [exact (bound x z).1; exact neg_nonpos.mpr hB]
  upper x z := by split <;> [exact (bound x z).2; exact le_rfl]

variable (o : FinLatticeSites 3 L)

/-- After pinning the exterior, both sign-related replicas have the conditional
layer law. The reveal works for every background and every choice of good sites. -/
theorem pinned (i : Fin n) (H : Field L) (hB : 0 ≤ B)
    (bound : ∀ x z, starWeight βv x H z ∈ Set.Icc (-B) 0)
    (hρ : 1 - Real.exp (-B) ≤ ρ) (h1 : 1 ≤ d) (hd : d < R) (hR : 2 * R ≤ L)
    (good : Site → Prop) :
    let ν := layerKernel βv ((vertical o i.val (0, 0)).site 2) H
    ∀ᵐ z ∂ν, Nonempty (Reveal (Sample L) (condExpKernel ν (exterior o i.val R).val z)
      (link (vertical o i.val (0, 0))) starts (horizon o d n) d good ρ) := by
  let t := (vertical o i.val (0, 0)).site 2
  let D := stars t H hB bound
  let μ : Measure (Field L) := Measure.pi fun _ ↦ su2Haar
  let T := fun A z ↦ sign o i.val d A * z
  have hT : ∀ A, MeasurePreserving (T A) μ μ :=
    fun A ↦ measurePreserving_mul_left μ (sign o i.val d A)
  have ha : ∀ A z x, A x = true → D.V x (T A z) = D.V x z := by
    intro A z x hx
    simp only [D, stars, T, starWeight]
    unfold splice
    rw [active_splice o i.val d A hx
      (show (0 : Fin 3) < 2 by decide) H z, active_splice o i.val d A hx
      (show (1 : Fin 3) < 2 by decide) H z]
  have he : ∀ A s, MeasurableSet[(exterior o i.val R).val] s → T A ⁻¹' s = s :=
    fun A _ hs ↦ Set.ext (fixed_exterior o i.val d A hd hs)
  have hc := D.coupling μ (exterior o i.val R) T hT ha he
  have hr : D.rate ≤ ρ := hρ
  filter_upwards [hc] with z hz
  obtain ⟨hp, hl, hh, hm, hj⟩ := hz
  exact reveal o d Prod.snd i h1 hd hR (D.rate_nonneg.trans hr) good hl hh hm
    (ae_of_all _ fun _ ↦ rfl)
    (fun s ↦ (hj s).trans (pow_le_pow_left₀ D.rate_nonneg hr _))

/-- Physical transmission at any admissible depth, using empty bad events. -/
def transmission (βh : ℝ) (hB : 0 ≤ B)
    (bound : ∀ H : Field L, ∀ x z, starWeight βv x H z ∈ Set.Icc (-B) 0)
    (hρ : 1 - Real.exp (-B) ≤ 1 / 16) (h1 : 1 ≤ d) (hd : d < R)
    (hR : 2 * R ≤ L) (hn : n ≤ L) :
    Transmission (Sample L) (gaugeLaw L βh βv) o R n d 1 where
  κ i := layerKernel βv ((vertical o i.val (0, 0)).site 2)
  markov _ := inferInstance
  resample := gaugeLaw_resamples o βh βv hn
  starts := starts
  size := starts_spec.1
  near := starts_spec.2
  N := horizon o d n
  bad _ := ∅
  measurable _ := MeasurableSet.empty
  joint t := by
    rcases t.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · have h : (⋂ j ∈ t, (∅ : Set (Field L))) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hx ↦ Set.mem_iInter₂.mp hx i hi
      rw [h, measureReal_empty]
      positivity
  reveal := ae_of_all _ fun H i ↦ pinned o i H hB (bound H) hρ h1 hd hR _

/-- The finite anisotropic Wilson rectangle has exponential area decay when
the uniform star activation rate is at most one sixteenth. Widths below the
cutoff use the one-rail height bound. The horizontal coupling is unrestricted. -/
theorem area (βh : ℝ) (hv : 0 ≤ βv) (hB : 0 ≤ B)
    (bound : ∀ H : Field L, ∀ x z, starWeight βv x H z ∈ Set.Icc (-B) 0)
    (hρ : 1 - Real.exp (-B) ≤ 1 / 16) (hr : 0 < R) (hR : 2 * R ≤ L) (hn : n ≤ L) :
    |∫ H, loop o R n H ∂gaugeLaw L βh βv| ≤ Real.exp (-rate βv 1 1 0 * R * n) := by
  apply area_law (W := Sample L) βh hv o (by decide) hr hR hn
  intro h
  unfold cutoff at h
  exact ⟨transmission o βh hB bound hρ (by omega) (by omega) hR hn⟩

end SKEFTHawking.LatticeGauge.CoarseWilson.StarLayerReveal
