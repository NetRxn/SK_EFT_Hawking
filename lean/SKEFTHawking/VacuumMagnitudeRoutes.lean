import SKEFTHawking.ADWEffectivePotential
import SKEFTHawking.DeSitterVacuumScale

/-!
# Which routes in this library reach the observed vacuum density

`DeSitterVacuumScale` shows that the fourth power of the de Sitter temperature misses the observed
density by more than 120 orders of magnitude. This file treats the other routes the library offers.

## Main results

* `powerLaw_hubble`, `powerLaw_density_iff`: a flat universe with `a = tⁿ` has
  `ρ = 3n²/(8πG t²)` and no other density.
* `matter_age_density`: for matter-like expansion, `n = 2/3`, this density at the measured age of
  the Universe lies between 0.70 and 0.72 of the observed vacuum density. This is the magnitude
  of the oscillating vacuum of arXiv:0806.2805, Eq. (5.16). The age is an input.
* `electroweak_remnant_scale`: the remnant density `E⁸/M⁴` of arXiv:1102.3152 with unit coefficient
  equals the observed density only for `E` between 5.2 and 5.3 TeV. `electroweak_remnant_small`
  shows that at `E ≤ 250 GeV` it is below `10⁻¹⁰` of the observed density.
* `depth_attained`: the condensation energy of the tetrad gap model takes every positive value as
  the coupling varies, so the model alone selects no magnitude.
* `coupling_near_critical_of_depth_le`, `tuning_at_observed_density`: a small depth needs a coupling
  close to critical. At the observed density with a cutoff of at least `10²⁷ eV` the coupling
  matches the critical one to better than one part in `10²⁸`.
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

/-- **Matter-like expansion at the measured age gives 0.70 to 0.72 of the observed density.**
    `G` and `t` are in powers of eV, for `t` between 13.76 and 13.81 billion years. -/
theorem matter_age_density {G t ρ s : ℝ} (hG₁ : 6.70e-57 ≤ G) (hG₂ : G ≤ 6.72e-57)
    (ht₁ : 6.60e32 ≤ t) (ht₂ : t ≤ 6.62e32) (hs₁ : 2.54e-11 ≤ s) (hs₂ : s ≤ 2.56e-11)
    (hρ : ρ = 3 * (2 / 3) ^ 2 / (8 * π * G * t ^ 2)) : 0.70 * s < ρ ∧ ρ < 0.72 * s := by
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
    calc 0.70 * s * (8 * π * G * t ^ 2)
        ≤ 0.70 * 2.56e-11 * (8 * 3.1416 * 6.72e-57 * 6.62e32 ^ 2) := by gcongr
      _ < _ := by norm_num
  · rw [div_lt_iff₀ hD]
    calc (3 * (2 / 3) ^ 2 : ℝ)
        < 0.72 * 2.54e-11 * (8 * 3.1415 * 6.70e-57 * 6.60e32 ^ 2) := by norm_num
      _ ≤ _ := by gcongr

/-! ## The electroweak remnant -/

/-- **The electroweak remnant `E⁸/M⁴` needs a scale between 5.2 and 5.3 TeV.** `M` is the Planck
    energy `G^(−1/2)`; all quantities are in powers of eV. -/
theorem electroweak_remnant_scale {E M s : ℝ} (hE : 0 < E) (hM₁ : 1.22e28 ≤ M)
    (hM₂ : M ≤ 1.222e28) (hs₁ : 2.54e-11 ≤ s) (hs₂ : s ≤ 2.56e-11) (h : E ^ 8 / M ^ 4 = s) :
    5.2e12 < E ∧ E < 5.3e12 := by
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) hM₁
  have hs : 0 < s := lt_of_lt_of_le (by norm_num) hs₁
  rw [div_eq_iff (by positivity)] at h
  constructor
  · refine lt_of_pow_lt_pow_left₀ 8 hE.le ?_
    calc (5.2e12 : ℝ) ^ 8 < 2.54e-11 * 1.22e28 ^ 4 := by norm_num
      _ ≤ s * M ^ 4 := by gcongr
      _ = E ^ 8 := h.symm
  · refine lt_of_pow_lt_pow_left₀ 8 (by norm_num) ?_
    calc E ^ 8 = s * M ^ 4 := h
      _ ≤ 2.56e-11 * 1.222e28 ^ 4 := by gcongr
      _ < 5.3e12 ^ 8 := by norm_num

/-- At the electroweak scale itself the remnant is below `10⁻¹⁰` of the observed density. -/
theorem electroweak_remnant_small {E M s : ℝ} (hE : 0 < E) (hE₂ : E ≤ 2.5e11)
    (hM₁ : 1.22e28 ≤ M) (hs₁ : 2.54e-11 ≤ s) : E ^ 8 / M ^ 4 < 1e-10 * s := by
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) hM₁
  rw [div_lt_iff₀ (by positivity)]
  calc E ^ 8 ≤ 2.5e11 ^ 8 := by gcongr
    _ < 1e-10 * 2.54e-11 * 1.22e28 ^ 4 := by norm_num
    _ ≤ 1e-10 * s * M ^ 4 := by gcongr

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

/-- The distance from criticality, `slope u = 1 − G_c/G`, is bounded by the depth. -/
theorem slope_pow_le_depthShape {u : ℝ} (hu : 0 < u) : slope u ^ 4 ≤ 96 * depthShape u := by
  have hs0 := slope_pos hu
  have h3 := log_two_gt_d9
  rcases le_total u 1 with h1 | h1
  · -- the depth is at least `u²/6`, and `slope u` is at most `2√u`
    have hd : u ^ 2 / 6 ≤ depthShape u := by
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
    have hr : 0 < √u := sqrt_pos.2 hu
    have hle : slope u ≤ 2 * √u := by
      have e : (1 / √u) ^ 2 = 1 / u := by rw [div_pow, sq_sqrt hu.le, one_pow]
      have hr' : 0 < 1 / √u := by positivity
      have h5 : log (1 / u + 1) ≤ 2 * log (1 / √u + 1) := by
        refine (log_le_log (by positivity) (show _ ≤ (1 / √u + 1) ^ 2 by nlinarith)).trans ?_
        rw [log_pow]; norm_num
      have h6 := log_le_sub_one_of_pos (show 0 < 1 / √u + 1 by positivity)
      have h7 : log (1 / u + 1) ≤ 2 * (1 / √u) := by linarith
      calc slope u ≤ u * (2 * (1 / √u)) := mul_le_mul_of_nonneg_left h7 hu.le
        _ = 2 * √u := by
          rw [mul_left_comm, mul_one_div, div_sqrt]
    calc slope u ^ 4 ≤ (2 * √u) ^ 4 := pow_le_pow_left₀ hs0.le hle 4
      _ = 16 * u ^ 2 := by
        rw [mul_pow, show √u ^ 4 = (√u ^ 2) ^ 2 by ring, sq_sqrt hu.le]; norm_num
      _ ≤ 96 * depthShape u := by linarith
  · -- beyond the cutoff scale the depth is at least `1/6`, and `slope u < 1`
    have h2 : log (1 + u) = log 2 + log ((1 + u) / 2) := by
      rw [← log_mul (by norm_num) (by positivity)]; congr 1; ring
    have h4 := one_sub_inv_le_log_of_pos (show 0 < (1 + u) / 2 by positivity)
    have h5 : ((1 + u) / 2)⁻¹ = 2 * (1 / (u + 1)) := by rw [inv_div]; ring
    have h6 : 1 / (u + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h7 := mul_lt_mul_of_pos_left (lt_slope hu) hu
    have e : u * (u / (u + 1)) = u - 1 + 1 / (u + 1) := by field_simp; ring
    have hd : 1 / 6 ≤ depthShape u := by rw [depthShape]; linarith
    have := pow_le_one₀ (n := 4) hs0.le (slope_lt_one hu).le
    linarith

/-- **A shallow minimum needs a coupling close to critical.** -/
theorem coupling_near_critical_of_depth_le {G Λ N C δ : ℝ} (hG : 0 < G) (hΛ : 0 < Λ)
    (hN : 0 < N) (hC : 0 < C) (hgap : gapOperator G N Λ C = C)
    (hδ : -effectivePotential G Λ N C ≤ δ) :
    0 < 1 - critical_coupling Λ N / G ∧
      (1 - critical_coupling Λ N / G) ^ 4 ≤ 3072 * π ^ 2 * δ / (N * Λ ^ 4) := by
  have hπ := pi_pos
  have hu : 0 < (C / Λ) ^ 2 := by positivity
  have hs := (gap_iff_slope hG hΛ hN hC).1 hgap
  rw [← hs]
  refine ⟨slope_pos hu, (slope_pow_le_depthShape hu).trans ?_⟩
  rw [depth_eq_shape hG hΛ hN hC hgap] at hδ
  rw [le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left hδ (show 0 ≤ 3072 * π ^ 2 by positivity)
  have e : 3072 * π ^ 2 * (N * Λ ^ 4 / (32 * π ^ 2) * depthShape ((C / Λ) ^ 2)) =
      96 * depthShape ((C / Λ) ^ 2) * (N * Λ ^ 4) := by field_simp; ring
  linarith

/-- **At the observed density the coupling is critical to one part in `10²⁸`.** The cutoff is in
    eV and the density in eV⁴; the bound covers every cutoff from `10²⁷ eV` up. -/
theorem tuning_at_observed_density {G Λ N C : ℝ} (hG : 0 < G) (hΛ : 1e27 ≤ Λ) (hN : 1 ≤ N)
    (hC : 0 < C) (hgap : gapOperator G N Λ C = C)
    (hδ : -effectivePotential G Λ N C ≤ 2.4e-3 ^ 4) :
    0 < 1 - critical_coupling Λ N / G ∧ 1 - critical_coupling Λ N / G < 1e-28 := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  obtain ⟨h1, h2⟩ := coupling_near_critical_of_depth_le hG hΛ0 (by linarith) hC hgap hδ
  refine ⟨h1, lt_of_pow_lt_pow_left₀ 4 (by norm_num) (h2.trans_lt ?_)⟩
  have hπ := pi_lt_d2
  have hπ0 := pi_pos
  have h3 : (1e27 : ℝ) ^ 4 ≤ N * Λ ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hΛ 4
    have h4 : 0 < Λ ^ 4 := by positivity
    nlinarith
  rw [div_lt_iff₀ (by positivity)]
  calc 3072 * π ^ 2 * 2.4e-3 ^ 4 ≤ 3072 * 3.15 ^ 2 * 2.4e-3 ^ 4 := by gcongr
    _ < 1e-28 ^ 4 * 1e27 ^ 4 := by norm_num
    _ ≤ _ := by gcongr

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
