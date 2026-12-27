import SKEFTHawking.ADWEffectivePotential
import SKEFTHawking.DeSitterVacuumScale

/-!
# Vacuum density estimates compared with the observed value

`DeSitterVacuumScale` shows that the fourth power of the de Sitter temperature misses the observed
density by more than 120 orders of magnitude. This file bounds four other estimates: a density that
falls as the inverse square of the age, the electroweak remnant, the condensation energy of the
tetrad gap model, and the exponentially small transition scale.

## Main results

* `powerLaw_hubble`, `powerLaw_density_iff`: a flat universe with `a = tⁿ` has
  `ρ = 3n²/(8πG t²)` and no other density.
* `matter_age_density`: a flat universe that contains only matter, `n = 2/3`, has at the measured
  age a density between 0.69 and 0.73 of the observed vacuum density. The age is an input.
* `oscillating_vacuum_density`: the averaged oscillating vacuum of arXiv:0806.2805 has at most half
  of that density (Eq. (5.17) there), so between 0.34 and 0.37 of the observed value for a matter
  equation of state `w > 0`. For `w = 0` the source gives a further reduction factor.
* `electroweak_remnant_scale`: the remnant density `E⁸/M⁴` of arXiv:1102.3152, with unit coefficient
  and the reduced Planck energy `M` used there, equals the observed density only for `E` between
  2.3 and 2.4 TeV. `electroweak_remnant_small` shows that at `E ≤ 250 GeV` it is below `2·10⁻⁸` of
  the observed density.
* `depth_attained`: the condensation energy of the tetrad gap model takes every positive value as
  the coupling varies, so the model alone selects no magnitude.
* `coupling_near_critical_of_depth_le`, `tuning_at_observed_density`: a small depth needs a coupling
  close to critical. At the observed density with a cutoff of at least `10²⁷ eV` and at least one fermion species, the distance
  `1 − G_c/G` from the critical coupling is below `2·10⁻⁵⁵`.
* `exists_unique_coupling_transition_scale`: the exponentially small scale `Λ·exp(−1/g)` also takes
  every value below the cutoff.

## Scope

The measured age, Newton constant and density enter as hypotheses on intervals. The depth is
measured from the uncondensed state and is negative there; these theorems bound its size. They do
not address how a condensation energy gravitates.
-/

noncomputable section
open Real Set Filter Topology

namespace SKEFTHawking.VacuumMagnitudeRoutes
open ADWMechanism (critical_coupling)
open TetradGapEquation (gapOperator)
open ADWEffectivePotential

/-! ## Power-law expansion at a given age -/

/-- The Hubble rate of the scale factor `tⁿ` is `n/t`. -/
theorem powerLaw_hubble (n : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ => s ^ n) t / t ^ n = n / t := by
  rw [(hasDerivAt_rpow_const (Or.inl ht.ne')).deriv, rpow_sub_one ht.ne']
  have := (rpow_pos_of_pos ht n).ne'
  field_simp

/-- A flat universe expanding as `tⁿ` has density `3n²/(8πG t²)`. -/
theorem powerLaw_density_iff {G t : ℝ} (hG : 0 < G) (ht : 0 < t) (n ρ a : ℝ) :
    FLRWDynamics.hubbleSquared G ρ 0 a = (deriv (fun s : ℝ => s ^ n) t / t ^ n) ^ 2 ↔
      ρ = 3 * n ^ 2 / (8 * π * G * t ^ 2) := by
  have hπ := pi_pos
  rw [powerLaw_hubble n ht, FLRWDynamics.hubbleSquared_flat]
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · rintro rfl
    field_simp

/-- **Matter-like expansion at the measured age gives 0.69 to 0.73 of the observed density.**
    `G` and `t` are in powers of eV, for `t` between 13.77 and 13.80 billion years. The window for `s`
    contains the Planck 2018 central values with and without baryon acoustic oscillation data. -/
theorem matter_age_density {G t ρ s : ℝ} (hG₁ : 6.70e-57 ≤ G) (hG₂ : G ≤ 6.72e-57)
    (ht₁ : 6.60e32 ≤ t) (ht₂ : t ≤ 6.62e32) (hs₁ : 2.50e-11 ≤ s) (hs₂ : s ≤ 2.58e-11)
    (hρ : ρ = 3 * (2 / 3) ^ 2 / (8 * π * G * t ^ 2)) : 0.69 * s < ρ ∧ ρ < 0.73 * s := by
  have hπ₁ := pi_gt_d4
  have hπ₂ := pi_lt_d4
  have hG : 0 < G := lt_of_lt_of_le (by norm_num) hG₁
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) ht₁
  have hD : 0 < 8 * π * G * t ^ 2 := by positivity
  have lo : 8 * 3.1415 * 6.70e-57 * 6.60e32 ^ 2 ≤ 8 * π * G * t ^ 2 := by gcongr
  have hi : 8 * π * G * t ^ 2 ≤ 8 * 3.1416 * 6.72e-57 * 6.62e32 ^ 2 := by gcongr
  subst hρ
  constructor
  · rw [lt_div_iff₀ hD]
    calc 0.69 * s * (8 * π * G * t ^ 2)
        ≤ 0.69 * 2.58e-11 * (8 * 3.1416 * 6.72e-57 * 6.62e32 ^ 2) := by gcongr
      _ < _ := by norm_num
  · rw [div_lt_iff₀ hD]
    calc (3 * (2 / 3) ^ 2 : ℝ)
        < 0.73 * 2.50e-11 * (8 * 3.1415 * 6.70e-57 * 6.60e32 ^ 2) := by norm_num
      _ ≤ _ := by gcongr

/-- **The averaged oscillating vacuum has about a third of the observed density.** The factor
    `1/2` is Eq. (5.17) of arXiv:0806.2805, for a matter equation of state `w > 0`. It enters here as
    a hypothesis. -/
theorem oscillating_vacuum_density {G t ρ ρV s : ℝ} (hG₁ : 6.70e-57 ≤ G) (hG₂ : G ≤ 6.72e-57)
    (ht₁ : 6.60e32 ≤ t) (ht₂ : t ≤ 6.62e32) (hs₁ : 2.50e-11 ≤ s) (hs₂ : s ≤ 2.58e-11)
    (hρ : ρ = 3 * (2 / 3) ^ 2 / (8 * π * G * t ^ 2)) (hV : ρV = ρ / 2) :
    0.34 * s < ρV ∧ ρV < 0.37 * s := by
  obtain ⟨h1, h2⟩ := matter_age_density hG₁ hG₂ ht₁ ht₂ hs₁ hs₂ hρ
  have hs : 0 < s := lt_of_lt_of_le (by norm_num) hs₁
  subst hV
  constructor <;> linarith

/-! ## The electroweak remnant -/

/-- **The electroweak remnant `E⁸/M⁴` needs a scale between 2.3 and 2.4 TeV.** `M` is the reduced
    Planck energy `(8πG)^(−1/2)`, as in arXiv:1102.3152; all quantities are in powers of eV. -/
theorem electroweak_remnant_scale {E M s : ℝ} (hE : 0 < E) (hM₁ : 2.43e27 ≤ M)
    (hM₂ : M ≤ 2.44e27) (hs₁ : 2.50e-11 ≤ s) (hs₂ : s ≤ 2.58e-11) (h : E ^ 8 / M ^ 4 = s) :
    2.3e12 < E ∧ E < 2.4e12 := by
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) hM₁
  have hs : 0 < s := lt_of_lt_of_le (by norm_num) hs₁
  rw [div_eq_iff (by positivity)] at h
  constructor
  · refine lt_of_pow_lt_pow_left₀ 8 hE.le ?_
    calc (2.3e12 : ℝ) ^ 8 < 2.50e-11 * 2.43e27 ^ 4 := by norm_num
      _ ≤ s * M ^ 4 := by gcongr
      _ = E ^ 8 := h.symm
  · refine lt_of_pow_lt_pow_left₀ 8 (by norm_num) ?_
    calc E ^ 8 = s * M ^ 4 := h
      _ ≤ 2.58e-11 * 2.44e27 ^ 4 := by gcongr
      _ < 2.4e12 ^ 8 := by norm_num

/-- For `E ≤ 250 GeV` the remnant is below `2·10⁻⁸` of the observed density. The source takes the
    electroweak scale as about 1 TeV. -/
theorem electroweak_remnant_small {E M s : ℝ} (hE : 0 < E) (hE₂ : E ≤ 2.5e11)
    (hM₁ : 2.43e27 ≤ M) (hs₁ : 2.50e-11 ≤ s) : E ^ 8 / M ^ 4 < 2e-8 * s := by
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) hM₁
  rw [div_lt_iff₀ (by positivity)]
  calc E ^ 8 ≤ 2.5e11 ^ 8 := by gcongr
    _ < 2e-8 * 2.50e-11 * 2.43e27 ^ 4 := by norm_num
    _ ≤ 2e-8 * s * M ^ 4 := by gcongr

/-! ## The condensation energy of the gap model -/

/-- The depth at the minimum, in units of `NΛ⁴/(32π²)`, for the squared magnitude `u`. -/
def depthShape (u : ℝ) : ℝ := log (1 + u) - u + u * slope u

theorem slope_lt_one {u : ℝ} (hu : 0 < u) : slope u < 1 := by
  have h := log_lt_sub_one_of_pos (show 0 < 1 / u + 1 by positivity)
    (by have : 0 < 1 / u := by positivity
        linarith)
  calc slope u < u * (1 / u + 1 - 1) := mul_lt_mul_of_pos_left h hu
    _ = 1 := by field_simp; ring

theorem slope_pos {u : ℝ} (hu : 0 < u) : 0 < slope u :=
  (by positivity : 0 < u / (u + 1)).trans (lt_slope hu)

theorem depth_eq_shape {G Λ N C : ℝ} (hG : 0 < G) (hΛ : 0 < Λ) (hN : 0 < N) (hC : 0 < C)
    (hgap : gapOperator G N Λ C = C) :
    -effectivePotential G Λ N C = N * Λ ^ 4 / (32 * π ^ 2) * depthShape ((C / Λ) ^ 2) := by
  have hs := (gap_iff_slope hG hΛ hN hC).1 hgap
  rw [effectivePotential_eq_shape hG hΛ hN, shape_eq_of_slope_eq hs, ← hs, depthShape]
  ring

theorem depthShape_ge_log {u : ℝ} (hu : 0 < u) : log (1 + u) - 1 ≤ depthShape u := by
  have h := mul_lt_mul_of_pos_left (lt_slope hu) hu
  have e : u * (u / (u + 1)) = u - 1 + 1 / (u + 1) := by field_simp; ring
  have : 0 < 1 / (u + 1) := by positivity
  rw [depthShape]; linarith

theorem depthShape_le {u : ℝ} (hu : 0 < u) : depthShape u ≤ u := by
  have h1 := log_le_sub_one_of_pos (show 0 < 1 + u by positivity)
  have h2 := mul_lt_mul_of_pos_left (slope_lt_one hu) hu
  rw [depthShape]; linarith

theorem continuousOn_depthShape : ContinuousOn depthShape (Ioi 0) := by
  have h1 : ContinuousOn slope (Ioi 0) := fun u hu =>
    (hasDerivAt_slope hu).continuousAt.continuousWithinAt
  refine ((ContinuousOn.log (by fun_prop) fun u hu => ?_).sub continuousOn_id).add
    (continuousOn_id.mul h1)
  have : (0 : ℝ) < u := hu
  positivity

/-- **Every positive depth is reached at some coupling above critical.** -/
theorem depth_attained {Λ N δ : ℝ} (hΛ : 0 < Λ) (hN : 0 < N) (hδ : 0 < δ) :
    ∃ G C, critical_coupling Λ N < G ∧ 0 < C ∧ gapOperator G N Λ C = C ∧
      effectivePotential G Λ N C = -δ := by
  have hπ := pi_pos
  have hc := ADWMechanism.critical_coupling_pos hΛ hN
  set K := N * Λ ^ 4 / (32 * π ^ 2) with hK
  have hK0 : 0 < K := by positivity
  set y := δ / K with hy
  have hy0 : 0 < y := by positivity
  have hb : y ≤ exp (y + 1) - 1 := by linarith [add_one_le_exp (y + 1)]
  have hb0 : 0 < exp (y + 1) - 1 := hy0.trans_le hb
  obtain ⟨u, hu, huy⟩ : y ∈ depthShape '' Icc y (exp (y + 1) - 1) := by
    refine intermediate_value_Icc hb
      (continuousOn_depthShape.mono fun x hx => hy0.trans_le hx.1) ⟨depthShape_le hy0, ?_⟩
    have := depthShape_ge_log hb0
    rwa [add_sub_cancel, log_exp, add_sub_cancel_right] at this
  have hu0 : 0 < u := hy0.trans_le hu.1
  have hs1 : 0 < 1 - slope u := sub_pos.2 (slope_lt_one hu0)
  have hG : 0 < critical_coupling Λ N / (1 - slope u) := by positivity
  have hC : 0 < Λ * √u := by positivity
  have hsq : (Λ * √u / Λ) ^ 2 = u := by
    rw [mul_div_cancel_left₀ _ hΛ.ne', sq_sqrt hu0.le]
  have hgap : gapOperator (critical_coupling Λ N / (1 - slope u)) N Λ (Λ * √u) = Λ * √u := by
    rw [gap_iff_slope hG hΛ hN hC, hsq]
    field_simp
    ring
  refine ⟨_, _, ?_, hC, hgap, ?_⟩
  · rw [lt_div_iff₀ hs1]
    nlinarith [slope_pos hu0]
  · have h := depth_eq_shape hG hΛ hN hC hgap
    rw [hsq, huy, ← hK, hy, mul_div_cancel₀ _ hK0.ne'] at h
    linarith

/-- For a condensate below the cutoff, the depth is at least `u²/6`. -/
theorem sq_le_depthShape {u : ℝ} (hu : 0 < u) (h1 : u ≤ 1) : u ^ 2 / 6 ≤ depthShape u := by
  have h3 := log_two_gt_d9
  have hl : u - u ^ 2 / 2 ≤ log (1 + u) := by
    refine le_trans ?_ (le_log_one_add_of_nonneg hu.le)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_pos hu 3]
  have h2 : log 2 ≤ log (1 / u + 1) :=
    log_le_log (by norm_num) (by linarith [(one_le_div hu).2 h1])
  have h4 : u ^ 2 * log 2 ≤ u * slope u := by
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg u)
    unfold ADWEffectivePotential.slope
    linarith
  rw [depthShape]
  nlinarith [mul_pos hu hu]

/-- For a condensate beyond the cutoff, the depth is at least `1/6`. -/
theorem sixth_le_depthShape {u : ℝ} (h1 : 1 ≤ u) : 1 / 6 ≤ depthShape u := by
  have hu : 0 < u := by linarith
  have h3 := log_two_gt_d9
  have h2 : log (1 + u) = log 2 + log ((1 + u) / 2) := by
    rw [← log_mul (by norm_num) (by positivity)]; congr 1; ring
  have h4 := one_sub_inv_le_log_of_pos (show 0 < (1 + u) / 2 by positivity)
  have h5 : ((1 + u) / 2)⁻¹ = 2 * (1 / (u + 1)) := by rw [inv_div]; ring
  have h6 : 1 / (u + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h7 := mul_lt_mul_of_pos_left (lt_slope hu) hu
  have e : u * (u / (u + 1)) = u - 1 + 1 / (u + 1) := by field_simp; ring
  rw [depthShape]; linarith

/-- **A shallow minimum needs a coupling close to critical.** If the depth in units of
    `NΛ⁴/(32π²)` is at most `v²/6` with `v < 1`, then `1 − G_c/G ≤ v·log(1/v + 1)`. -/
theorem coupling_near_critical_of_depth_le {G Λ N C v : ℝ} (hG : 0 < G) (hΛ : 0 < Λ)
    (hN : 0 < N) (hC : 0 < C) (hgap : gapOperator G N Λ C = C) (hv : 0 < v) (hv1 : v < 1)
    (hδ : -effectivePotential G Λ N C ≤ N * Λ ^ 4 / (32 * π ^ 2) * (v ^ 2 / 6)) :
    0 < 1 - critical_coupling Λ N / G ∧
      1 - critical_coupling Λ N / G ≤ v * log (1 / v + 1) := by
  have hπ := pi_pos
  have hu : 0 < (C / Λ) ^ 2 := by positivity
  rw [← (gap_iff_slope hG hΛ hN hC).1 hgap]
  rw [depth_eq_shape hG hΛ hN hC hgap] at hδ
  have hd := le_of_mul_le_mul_left hδ (by positivity)
  have hu1 : (C / Λ) ^ 2 ≤ 1 := by
    by_contra h
    have := sixth_le_depthShape (not_le.1 h).le
    nlinarith
  have huv : (C / Λ) ^ 2 ≤ v :=
    le_of_sq_le_sq (by linarith [sq_le_depthShape hu hu1]) hv.le
  exact ⟨slope_pos hu, slope_strictMonoOn.monotoneOn hu hv huv⟩

/-- **At the observed density the coupling is critical to better than one part in `10⁵⁴`.** The
    cutoff is in eV and the density in eV⁴; the bound covers every cutoff from `10²⁷ eV` up
    and every species number `N ≥ 1`. -/
theorem tuning_at_observed_density {G Λ N C : ℝ} (hG : 0 < G) (hΛ : 1e27 ≤ Λ) (hN : 1 ≤ N)
    (hC : 0 < C) (hgap : gapOperator G N Λ C = C)
    (hδ : -effectivePotential G Λ N C ≤ 2.4e-3 ^ 4) :
    0 < 1 - critical_coupling Λ N / G ∧ 1 - critical_coupling Λ N / G < 2e-55 := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hπ := pi_lt_d2
  have hπ0 := pi_pos
  have h3 : (1e27 : ℝ) ^ 4 ≤ N * Λ ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hΛ 4
    have h4 : 0 < Λ ^ 4 := by positivity
    nlinarith
  obtain ⟨h1, h2⟩ := coupling_near_critical_of_depth_le (v := 1e-57) hG hΛ0 (by linarith) hC hgap
    (by norm_num) (by norm_num) (hδ.trans (by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc (2.4e-3 : ℝ) ^ 4 * (32 * π ^ 2) ≤ 2.4e-3 ^ 4 * (32 * 3.15 ^ 2) := by gcongr
        _ ≤ 1e27 ^ 4 * ((1e-57) ^ 2 / 6) := by norm_num
        _ ≤ _ := by gcongr))
  refine ⟨h1, h2.trans_lt ?_⟩
  have h5 : log (1 / 1e-57 + 1 : ℝ) ≤ 2 * 98 := by
    have h6 : (1 / 1e-57 + 1 : ℝ) ≤ 2 ^ (190 + 1) := by norm_num
    refine (log_le_log (by norm_num) h6).trans ?_
    rw [log_pow]
    have := log_two_lt_d9
    push_cast; linarith
  calc (1e-57 : ℝ) * log (1 / 1e-57 + 1) ≤ 1e-57 * (2 * 98) := by gcongr
    _ < 2e-55 := by norm_num

/-! ## The exponentially small scale -/

/-- **The scale `Λ·exp(−1/g)` takes every value below the cutoff at exactly one coupling.** -/
theorem exists_unique_coupling_transition_scale {Λ s : ℝ} (hs : 0 < s) (hsΛ : s < Λ) :
    ∃! g, 0 < g ∧ TetradGapEquation.T_c_vest Λ g = s := by
  have hΛ : 0 < Λ := hs.trans hsΛ
  have hl : 0 < log (Λ / s) := log_pos ((one_lt_div hs).2 hsΛ)
  refine ⟨1 / log (Λ / s), ⟨by positivity, ?_⟩, fun g hg => ?_⟩
  · rw [TetradGapEquation.T_c_vest, neg_div, one_div_one_div, exp_neg,
      exp_log (by positivity), inv_div, mul_div_cancel₀ _ hΛ.ne']
  · obtain ⟨hg0, h⟩ := hg
    have h1 : Λ / s = exp (1 / g) := by
      rw [← h, TetradGapEquation.T_c_vest, neg_div, exp_neg]
      field_simp
    rw [h1, log_exp, one_div_one_div]

end SKEFTHawking.VacuumMagnitudeRoutes
