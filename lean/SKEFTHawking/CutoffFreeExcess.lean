import SKEFTHawking.MicroscopicCoefficientMatch

/-!
# The cosmological constant excess without a cutoff

`HeatKernelExpansion.G_N_from_a2` and `MicroscopicCoefficientMatch.lambdaEmergMicroscopic`
depend on the same cutoff. The combination `Λ_emerg · G_N²` is dimensionless and the cutoff
cancels from it:

  `Λ_emerg · G_N² = 9 / N_f`.

Once Newton's constant is matched, the induced vacuum energy density is fixed by the number of
fields alone, and no choice of cutoff lowers it.

## Assumptions

* The matter content is `N_f` massless Dirac fields. Bosons would enter the vacuum energy with
  the opposite sign and the curvature term with their own supertrace, and are not included.
* One cutoff is common to the vacuum term and the curvature term, and there are no bare terms.
* The ADW rescaling parameter is `α_ADW = 1` unless it appears explicitly.

## Regulator

`lambdaEmergMicroscopic` is `a_0 Λ⁴`. The proper-time action `½ ∫ ds/s Tr e^{−sD²}`, cut off at
`s ≥ 1/Λ²`, which fixes `G_N_from_a2`, gives a quarter of that
(`regulatedVacuumEnergy_sharpCutoff`), so the product with both couplings taken from that one
action is `9 / (4 N_f)`. For a smooth weight `w(s)` in place of the sharp cutoff the product
depends on the shape of `w`, and `9 / (4 N_f)` is its minimum over weights with `0 ≤ w ≤ 1`
(`regulated_product_ge`). Weights that leave `[0, 1]`, as some subtractions with several
regulator masses do, are outside that class.
-/

noncomputable section

open Real MeasureTheory Set

namespace SKEFTHawking.CutoffFreeExcess

open SKEFTHawking.HeatKernelExpansion
open SKEFTHawking.MicroscopicCoefficientMatch

/-! ## The product identity -/

/-- **The cutoff cancels.** For every nonzero cutoff and number of Dirac fields, and every
`α_ADW`, the induced vacuum energy density times the square of the induced Newton constant is
`9 α² / N_f`. -/
theorem lambdaEmerg_mul_gNMicroscopic_sq {Λ N_f : ℝ} (hΛ : Λ ≠ 0) (hN : N_f ≠ 0) (α : ℝ) :
    lambdaEmergMicroscopic Λ N_f * gNMicroscopic Λ N_f α ^ 2 = 9 * α ^ 2 / N_f := by
  unfold lambdaEmergMicroscopic gNMicroscopic a0_dirac fourPiSqInv fourPiSq G_N_from_a2
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- **The cutoff cancels, at `α_ADW = 1`.** The product is `9 / N_f`. -/
theorem lambdaEmerg_mul_G_N_sq {Λ N_f : ℝ} (hΛ : Λ ≠ 0) (hN : N_f ≠ 0) :
    lambdaEmergMicroscopic Λ N_f * G_N_from_a2 Λ N_f ^ 2 = 9 / N_f := by
  simpa [gNMicroscopic] using lambdaEmerg_mul_gNMicroscopic_sq hΛ hN 1

/-! ## Consequences of matching Newton's constant -/

/-- **Lower bound with no cutoff in it.** If the induced Newton constant is at most `G` and
there are fewer than `Nmax` Dirac fields, the induced vacuum energy density exceeds
`9 / (Nmax G²)`, whatever the cutoff is. -/
theorem lambdaEmerg_gt_of_G_N_le {Λ N_f G Nmax : ℝ} (hΛ : 0 < Λ) (hN : 0 < N_f)
    (hG : G_N_from_a2 Λ N_f ≤ G) (hmax : N_f < Nmax) :
    9 / (Nmax * G ^ 2) < lambdaEmergMicroscopic Λ N_f := by
  have hg := G_N_from_a2_pos hΛ hN
  have hL := lambdaEmergMicroscopic_pos hΛ hN
  have hG0 : 0 < G := hg.trans_le hG
  have hM : 0 < Nmax := hN.trans hmax
  have hp := (eq_div_iff hN.ne').mp (lambdaEmerg_mul_G_N_sq hΛ.ne' hN.ne')
  rw [div_lt_iff₀ (by positivity), ← hp]
  calc lambdaEmergMicroscopic Λ N_f * G_N_from_a2 Λ N_f ^ 2 * N_f
      ≤ lambdaEmergMicroscopic Λ N_f * G ^ 2 * N_f := by gcongr
    _ < lambdaEmergMicroscopic Λ N_f * G ^ 2 * Nmax := by gcongr
    _ = lambdaEmergMicroscopic Λ N_f * (Nmax * G ^ 2) := by ring

/-- **Matching both couplings fixes the number of fields and the cutoff.** For given positive
values `G` and `L`, a positive cutoff and number of Dirac fields reproduce both exactly when
`N_f = 9 / (L G²)` and `Λ² = 6π / (N_f G)`. -/
theorem match_both_iff {Λ N_f G L : ℝ} (hΛ : 0 < Λ) (hN : 0 < N_f) (hG : 0 < G) (hL : 0 < L) :
    (G_N_from_a2 Λ N_f = G ∧ lambdaEmergMicroscopic Λ N_f = L) ↔
      N_f = 9 / (L * G ^ 2) ∧ Λ ^ 2 = 6 * π / (N_f * G) := by
  have hg : G_N_from_a2 Λ N_f = G ↔ Λ ^ 2 = 6 * π / (N_f * G) := by
    unfold G_N_from_a2
    rw [div_eq_iff (by positivity), eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith
  have hp := lambdaEmerg_mul_G_N_sq hΛ.ne' hN.ne'
  rw [← hg]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2] at hp
    exact ⟨by rw [hp]; field_simp, h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [h2] at hp
    have hG2 : G ^ 2 ≠ 0 := by positivity
    apply mul_right_cancel₀ hG2
    rw [hp, h1]
    field_simp

/-- **Keeping the number of fields and tuning `α_ADW` instead.** Matching both couplings then
needs `α² = N_f L G² / 9`, so the bounds of this module at `α_ADW = 1` do not extend to an
arbitrary `α_ADW`. -/
theorem alpha_sq_of_match_both {Λ N_f α G L : ℝ} (hΛ : Λ ≠ 0) (hN : N_f ≠ 0)
    (hG : gNMicroscopic Λ N_f α = G) (hL : lambdaEmergMicroscopic Λ N_f = L) :
    α ^ 2 = N_f * L * G ^ 2 / 9 := by
  have h := lambdaEmerg_mul_gNMicroscopic_sq hΛ hN α
  rw [hG, hL, eq_div_iff hN] at h
  linarith

/-! ## Observed values -/

/-- Newton's constant in GeV⁻², `6.70883 × 10⁻³⁹`, the value of `GRAV_PARAMS['G_N_OBS_GEV_M2']`
in `src/core/constants.py`. -/
def newtonObservedGeV : ℝ := 670883 / (10 : ℝ) ^ (44 : ℕ)

private lemma numeric_far : (10 : ℝ) ^ (23 : ℕ) * lambdaObservedGeV4 ≤
    9 / (2 * (10 : ℝ) ^ (100 : ℕ) * (7 / (10 : ℝ) ^ (39 : ℕ)) ^ 2) := by
  unfold lambdaObservedGeV4
  norm_num

private lemma numeric_standard : (10 : ℝ) ^ (122 : ℕ) * lambdaObservedGeV4 ≤
    9 / (49 * newtonObservedGeV ^ 2) := by
  unfold lambdaObservedGeV4 newtonObservedGeV
  norm_num

/-- **Excess for at most `10¹⁰⁰` Dirac fields.** If the induced Newton constant is at most
`7 × 10⁻³⁹ GeV⁻²`, which the observed value satisfies, the induced vacuum energy density is more
than `10²³` times the observed one, for every cutoff. -/
theorem lambdaEmerg_far_exceeds_observed {Λ N_f : ℝ} (hΛ : 0 < Λ) (hN : 0 < N_f)
    (hG : G_N_from_a2 Λ N_f ≤ 7 / (10 : ℝ) ^ (39 : ℕ)) (hmax : N_f ≤ (10 : ℝ) ^ (100 : ℕ)) :
    (10 : ℝ) ^ (23 : ℕ) * lambdaObservedGeV4 < lambdaEmergMicroscopic Λ N_f := by
  refine numeric_far.trans_lt ?_
  generalize (10 : ℝ) ^ (100 : ℕ) = n at hmax ⊢
  generalize 7 / (10 : ℝ) ^ (39 : ℕ) = G at hG ⊢
  exact lambdaEmerg_gt_of_G_N_le hΛ hN hG (by linarith)

/-- **Excess for at most 48 Dirac fields**, twice the 24 of three Standard Model generations
with right-handed neutrinos: a factor above `10¹²²` at every cutoff that reproduces the observed
Newton constant. This factor belongs to the prefactor `a_0 Λ⁴` of `lambdaEmergMicroscopic`. With the
vacuum term of the sharp proper-time cutoff, which is a quarter of that, the factor is a quarter of
this one, about `4 × 10¹²¹` for 48 fields; `regulated_excess_standard_content` gives `10¹²¹` for
every weight between zero and one. -/
theorem lambdaEmerg_excess_standard_content {Λ N_f : ℝ} (hΛ : 0 < Λ) (hN : 0 < N_f)
    (hG : G_N_from_a2 Λ N_f = newtonObservedGeV) (hmax : N_f ≤ 48) :
    (10 : ℝ) ^ (122 : ℕ) * lambdaObservedGeV4 < lambdaEmergMicroscopic Λ N_f := by
  have he := numeric_standard
  have h49 : N_f < 49 := by linarith
  generalize (10 : ℝ) ^ (122 : ℕ) * lambdaObservedGeV4 = L at he ⊢
  exact he.trans_lt (lambdaEmerg_gt_of_G_N_le hΛ hN hG.le h49)

/-- **Number of Dirac fields that reproduces both observed values.** It lies between
`7.69 × 10¹²³` and `7.70 × 10¹²³`. -/
theorem species_matching_observed {Λ N_f : ℝ} (hΛ : 0 < Λ) (hN : 0 < N_f)
    (hG : G_N_from_a2 Λ N_f = newtonObservedGeV)
    (hL : lambdaEmergMicroscopic Λ N_f = lambdaObservedGeV4) :
    769 * (10 : ℝ) ^ (121 : ℕ) < N_f ∧ N_f < 770 * (10 : ℝ) ^ (121 : ℕ) := by
  have h := ((match_both_iff hΛ hN (by unfold newtonObservedGeV; positivity)
    (by unfold lambdaObservedGeV4; positivity)).mp ⟨hG, hL⟩).1
  rw [h]
  unfold lambdaObservedGeV4 newtonObservedGeV
  constructor <;> norm_num

/-! ## One regulator for both couplings -/

/-- Inverse moment `∫₀^∞ w(s) s⁻ⁿ ds` of a proper-time weight. -/
def inverseMoment (n : ℕ) (w : ℝ → ℝ) : ℝ := ∫ s in Ioi 0, w s * (s ^ n)⁻¹

/-- Vacuum energy density of `N_f` Dirac fields from the action `½ ∫ ds/s w(s) Tr e^{−sD²}`: the
`a_0` term of the trace density is `a_0 s⁻²`. -/
def regulatedVacuumEnergy (w : ℝ → ℝ) (N_f : ℝ) : ℝ :=
  1 / 2 * a0_dirac N_f * inverseMoment 3 w

/-- Newton constant from the same action: the curvature term `a_2 s⁻¹ R` of the trace density
gives `1/(16π G) = −½ a_2 ∫ w(s) s⁻² ds`. -/
def regulatedNewton (w : ℝ → ℝ) (N_f : ℝ) : ℝ :=
  1 / (16 * π * (-(1 / 2) * inverseMoment 2 w * a2_R_coefficient N_f))

/-- The sharp cutoff `s > 1/Λ²`. -/
def sharpCutoff (Λ : ℝ) : ℝ → ℝ := (Ioi (1 / Λ ^ 2)).indicator 1

private lemma rpow_form (n : ℕ) {s : ℝ} (hs : 0 < s) : s ^ (-(n : ℝ)) = (s ^ n)⁻¹ := by
  rw [rpow_neg hs.le, rpow_natCast]

private lemma tail_integrable {n : ℕ} (hn : 1 < n) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ ↦ (s ^ n)⁻¹) (Ioi c) := by
  have hn' : -(n : ℝ) < -1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  exact (integrableOn_Ioi_rpow_of_lt hn' hc).congr_fun
    (fun s hs ↦ rpow_form n (hc.trans hs)) measurableSet_Ioi

private lemma tail_two {c : ℝ} (hc : 0 < c) : ∫ s in Ioi c, (s ^ 2)⁻¹ = c⁻¹ := by
  rw [← setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ rpow_form 2 (hc.trans hs)),
    integral_Ioi_rpow_of_lt (by norm_num) hc,
    show (-((2 : ℕ) : ℝ) + 1) = -((1 : ℕ) : ℝ) by norm_num, rpow_form 1 hc]
  norm_num

private lemma tail_three {c : ℝ} (hc : 0 < c) : ∫ s in Ioi c, (s ^ 3)⁻¹ = (c ^ 2)⁻¹ / 2 := by
  rw [← setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ rpow_form 3 (hc.trans hs)),
    integral_Ioi_rpow_of_lt (by norm_num) hc,
    show (-((3 : ℕ) : ℝ) + 1) = -((2 : ℕ) : ℝ) by norm_num, rpow_form 2 hc]
  norm_num

private lemma integral_cut {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    ∫ s in Ioi 0, (Ioi c).indicator f s = ∫ s in Ioi c, f s := by
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hc.le)]

private lemma moment_sharp (n : ℕ) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    inverseMoment n (sharpCutoff Λ) = ∫ s in Ioi (1 / Λ ^ 2), (s ^ n)⁻¹ := by
  rw [← integral_cut (by positivity : 0 < 1 / Λ ^ 2), inverseMoment]
  congr 1
  funext s
  unfold sharpCutoff
  by_cases h : s ∈ Ioi (1 / Λ ^ 2)
  · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, one_mul]
  · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]

/-- The sharp cutoff reproduces `G_N_from_a2`. -/
theorem regulatedNewton_sharpCutoff {Λ N_f : ℝ} (hΛ : Λ ≠ 0) (hN : N_f ≠ 0) :
    regulatedNewton (sharpCutoff Λ) N_f = G_N_from_a2 Λ N_f := by
  have hm : inverseMoment 2 (sharpCutoff Λ) = Λ ^ 2 := by
    rw [moment_sharp 2 hΛ, tail_two (by positivity)]
    simp
  rw [regulatedNewton, hm]
  unfold a2_R_coefficient fourPiSqInv fourPiSq G_N_from_a2
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- **The factor of four.** The sharp proper-time cutoff gives a quarter of
`lambdaEmergMicroscopic`. -/
theorem regulatedVacuumEnergy_sharpCutoff {Λ : ℝ} (hΛ : Λ ≠ 0) (N_f : ℝ) :
    regulatedVacuumEnergy (sharpCutoff Λ) N_f = lambdaEmergMicroscopic Λ N_f / 4 := by
  have hm : inverseMoment 3 (sharpCutoff Λ) = Λ ^ 4 / 2 := by
    rw [moment_sharp 3 hΛ, tail_three (by positivity)]
    field_simp
  rw [regulatedVacuumEnergy, hm, lambdaEmergMicroscopic]
  ring

/-- **The product with both couplings from one sharp proper-time cutoff** is `9 / (4 N_f)`. -/
theorem regulated_product_sharpCutoff {Λ N_f : ℝ} (hΛ : Λ ≠ 0) (hN : N_f ≠ 0) :
    regulatedVacuumEnergy (sharpCutoff Λ) N_f * regulatedNewton (sharpCutoff Λ) N_f ^ 2 =
      9 / (4 * N_f) := by
  rw [regulatedVacuumEnergy_sharpCutoff hΛ, regulatedNewton_sharpCutoff hΛ hN,
    div_mul_eq_mul_div, lambdaEmerg_mul_G_N_sq hΛ hN]
  field_simp

/-- The inverse moments of the sharp cutoff from the second on converge. -/
theorem sharpCutoff_integrableOn {n : ℕ} (hn : 1 < n) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    IntegrableOn (fun s ↦ sharpCutoff Λ s * (s ^ n)⁻¹) (Ioi 0) := by
  have hc : 0 < 1 / Λ ^ 2 := by positivity
  have he : (fun s ↦ sharpCutoff Λ s * (s ^ n)⁻¹) =
      (Ioi (1 / Λ ^ 2)).indicator fun s ↦ (s ^ n)⁻¹ := by
    funext s
    unfold sharpCutoff
    by_cases h : s ∈ Ioi (1 / Λ ^ 2)
    · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  rw [he]
  exact ((integrable_indicator_iff measurableSet_Ioi).mpr (tail_integrable hn hc)).integrableOn

/-- **The sharp cutoff satisfies all hypotheses on the weight in `regulated_product_ge`**, so with
`regulated_product_sharpCutoff` the bound there is attained inside its own class. -/
theorem sharpCutoff_admissible {Λ : ℝ} (hΛ : Λ ≠ 0) :
    (∀ s > 0, 0 ≤ sharpCutoff Λ s) ∧ (∀ s > 0, sharpCutoff Λ s ≤ 1) ∧
      IntegrableOn (fun s ↦ sharpCutoff Λ s * (s ^ 3)⁻¹) (Ioi 0) ∧
      0 < inverseMoment 2 (sharpCutoff Λ) := by
  refine ⟨fun s _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) s,
    fun s _ ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) s,
    sharpCutoff_integrableOn (by norm_num) hΛ, ?_⟩
  rw [moment_sharp 2 hΛ, tail_two (by positivity)]
  positivity

/-- Among weights between zero and one with a given positive second inverse moment, the third
inverse moment is smallest for the sharp cutoff. A positive second moment includes that its integral
converges, since a divergent one has the value zero here. -/
theorem inverseMoment_three_ge {w : ℝ → ℝ} (h0 : ∀ s > 0, 0 ≤ w s) (h1 : ∀ s > 0, w s ≤ 1)
    (hi3 : IntegrableOn (fun s ↦ w s * (s ^ 3)⁻¹) (Ioi 0))
    (hm : 0 < inverseMoment 2 w) :
    inverseMoment 2 w ^ 2 / 2 ≤ inverseMoment 3 w := by
  have hi2 : IntegrableOn (fun s ↦ w s * (s ^ 2)⁻¹) (Ioi 0) := by
    by_contra h
    exact hm.ne' (integral_undef h)
  set M := inverseMoment 2 w with hM
  have hc : 0 < M⁻¹ := inv_pos.mpr hm
  let k : ℝ → ℝ := fun s ↦ (s ^ 3)⁻¹ - M * (s ^ 2)⁻¹
  have hk : IntegrableOn k (Ioi M⁻¹) :=
    (tail_integrable (by norm_num) hc).sub ((tail_integrable (by norm_num) hc).const_mul M)
  have hkv : ∫ s in Ioi M⁻¹, k s = -(M ^ 2 / 2) := by
    rw [integral_sub (tail_integrable (by norm_num) hc)
      ((tail_integrable (by norm_num) hc).const_mul M), integral_const_mul, tail_two hc,
      tail_three hc]
    field_simp
    ring
  have hf : ∫ s in Ioi 0, (w s * (s ^ 3)⁻¹ - M * (w s * (s ^ 2)⁻¹)) =
      inverseMoment 3 w - M * M := by
    rw [integral_sub hi3 (hi2.const_mul M), integral_const_mul]
    rfl
  have hle : ∫ s in Ioi 0, (Ioi M⁻¹).indicator k s ≤
      ∫ s in Ioi 0, (w s * (s ^ 3)⁻¹ - M * (w s * (s ^ 2)⁻¹)) := by
    refine setIntegral_mono_on ?_ (hi3.sub (hi2.const_mul M)) measurableSet_Ioi ?_
    · exact ((integrable_indicator_iff measurableSet_Ioi).mpr hk).integrableOn
    · intro s hs
      have hs0 : 0 < s := hs
      have hks : k s = (s ^ 2)⁻¹ * (s⁻¹ - M) := by
        simp only [k]
        field_simp
      have he : w s * (s ^ 3)⁻¹ - M * (w s * (s ^ 2)⁻¹) = w s * k s := by
        simp only [k]
        ring
      have hq : 0 < (s ^ 2)⁻¹ := by positivity
      rw [he]
      by_cases h : s ∈ Ioi M⁻¹
      · rw [indicator_of_mem h]
        have hn : k s ≤ 0 := by
          rw [hks]
          exact mul_nonpos_of_nonneg_of_nonpos hq.le
            (sub_nonpos.mpr (inv_le_of_inv_le₀ hm (le_of_lt h)))
        nlinarith [h1 s hs0]
      · rw [indicator_of_notMem h]
        have hp : 0 ≤ k s := by
          rw [hks]
          exact mul_nonneg hq.le
            (sub_nonneg.mpr ((le_inv_comm₀ hm hs0).mpr (not_lt.mp h)))
        exact mul_nonneg (h0 s hs0) hp
  rw [integral_cut hc, hkv, hf] at hle
  nlinarith [hle]

/-- **No regulator in the class does better than the sharp cutoff.** For any proper-time weight
`0 ≤ w ≤ 1` with finite moments that induces a finite Newton constant, the vacuum energy density
times the square of that constant is at least `9 / (4 N_f)`. Equality holds for the sharp cutoff
by `regulated_product_sharpCutoff`, and that weight is in the class by `sharpCutoff_admissible`. -/
theorem regulated_product_ge {w : ℝ → ℝ} {N_f : ℝ} (hN : 0 < N_f)
    (h0 : ∀ s > 0, 0 ≤ w s) (h1 : ∀ s > 0, w s ≤ 1)
    (hi3 : IntegrableOn (fun s ↦ w s * (s ^ 3)⁻¹) (Ioi 0))
    (hm : 0 < inverseMoment 2 w) :
    9 / (4 * N_f) ≤ regulatedVacuumEnergy w N_f * regulatedNewton w N_f ^ 2 := by
  have h := inverseMoment_three_ge h0 h1 hi3 hm
  have he : regulatedVacuumEnergy w N_f * regulatedNewton w N_f ^ 2 =
      9 / (4 * N_f) * (inverseMoment 3 w / (inverseMoment 2 w ^ 2 / 2)) := by
    unfold regulatedVacuumEnergy regulatedNewton a0_dirac a2_R_coefficient fourPiSqInv fourPiSq
    have hπ : π ≠ 0 := pi_ne_zero
    field_simp
    ring
  rw [he]
  exact le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).mpr h)

/-- **Excess for at most 48 Dirac fields and every weight between zero and one.** If one proper-time
weight `w` gives both couplings and the induced Newton constant is the observed one, the vacuum
energy density is more than `10¹²¹` times the observed one. The sharp cutoff
(`sharpCutoff_admissible`) with `Λ² = 6π / (N_f G)` is an instance. -/
theorem regulated_excess_standard_content {w : ℝ → ℝ} {N_f : ℝ} (hN : 0 < N_f)
    (h0 : ∀ s > 0, 0 ≤ w s) (h1 : ∀ s > 0, w s ≤ 1)
    (hi3 : IntegrableOn (fun s ↦ w s * (s ^ 3)⁻¹) (Ioi 0))
    (hG : regulatedNewton w N_f = newtonObservedGeV) (hmax : N_f ≤ 48) :
    (10 : ℝ) ^ (121 : ℕ) * lambdaObservedGeV4 < regulatedVacuumEnergy w N_f := by
  have hG0 : 0 < newtonObservedGeV := by unfold newtonObservedGeV; positivity
  have hm0 : 0 ≤ inverseMoment 2 w := setIntegral_nonneg measurableSet_Ioi fun s hs ↦
    mul_nonneg (h0 s hs) (inv_nonneg.mpr (sq_nonneg s))
  have hm : 0 < inverseMoment 2 w := by
    refine hm0.lt_of_ne fun h ↦ hG0.ne ?_
    rw [← hG, regulatedNewton, ← h]
    simp
  have h := regulated_product_ge hN h0 h1 hi3 hm
  rw [hG] at h
  have h48 : 9 / (4 * 48) ≤ 9 / (4 * N_f) := by gcongr
  have hV := h48.trans h
  generalize regulatedVacuumEnergy w N_f = V at hV ⊢
  unfold newtonObservedGeV at hV
  unfold lambdaObservedGeV4
  norm_num at hV ⊢
  linarith

end SKEFTHawking.CutoffFreeExcess

end
