import SKEFTHawking.Electrothermal.BolometricFloors

/-!
# Bolometer error floors for a general thermal link, and their attainment

The phonon noise of a thermal link with a temperature gradient is `4 γ k_B T² G`, with
`0 < γ ≤ 1` for a bath no hotter than the bolometer. The floors of `BolometricFloors` are stated at
`γ = 1`, which overstates the noise when `γ < 1`. The theorems here need only `0 < γ`. Here the floors are stated at the link's own `γ`.

* `load_error_floor_gamma`: phonon noise at `γ`, the sensor's Johnson noise and a series load's.
* `phonon_error_floor_gamma`: any linear-filter, single-threshold Gaussian readout whose noise is
  white with density at least the phonon density at `γ`.
* `load_error_floor_gamma_attained`: for every model and every template of positive energy, the first
  floor is an equality for the matched filter and the midpoint threshold. The hypotheses of the
  floor are therefore jointly satisfiable, and its value cannot be raised.

The channel variances are constructed functionals. That a device has white, uncorrelated channels at
these densities and implements `h = s` is assumed. Where `R`, `1 + ℒ` or the responsivity vanishes,
the Johnson terms are zero by Lean's division convention, so the statement is only formal there.
-/

namespace SKEFTHawking.Electrothermal

open SKEFTHawking.Detection SKEFTHawking.QuantumNetwork MeasureTheory

namespace ETFModel

/-- One-sided noise power density of a bolometer with link factor `γ` and a series load `R_L` at
temperature `T_L`. -/
noncomputable def loadPSDGamma (m : ETFModel) (kB T γ T_L R_L : ℝ) : ℝ :=
  m.phononPSDGamma kB T γ + m.johnsonNEP kB T ^ 2 + m.loadJohnsonNEP kB T_L R_L ^ 2

theorem phononPSDGamma_pos (m : ETFModel) {kB T γ : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < m.G)
    (hγ : 0 < γ) : 0 < m.phononPSDGamma kB T γ := by
  unfold phononPSDGamma; positivity

theorem loadPSDGamma_pos (m : ETFModel) {kB T γ : ℝ} (T_L R_L : ℝ) (hkB : 0 < kB) (hT : 0 < T)
    (hG : 0 < m.G) (hγ : 0 < γ) : 0 < m.loadPSDGamma kB T γ T_L R_L := by
  have := m.phononPSDGamma_pos hkB hT hG hγ
  unfold loadPSDGamma; positivity

/-- Uncorrelated white channels add to a white total. -/
theorem isWhite_loadPSDGamma (m : ETFModel) {kB T γ T_L R_L Tw : ℝ} {Vtot : (ℝ → ℝ) → ℝ}
    {V : Fin 3 → (ℝ → ℝ) → ℝ} (hindep : IsUncorrelatedAt Finset.univ Vtot V)
    (hphonon : IsThermalFluctuationLimitedGamma (V 0) m kB T γ Tw)
    (hjohnson : IsWhiteFilteredVariance (V 1) (m.johnsonNEP kB T ^ 2) Tw)
    (hload : IsWhiteFilteredVariance (V 2) (m.loadJohnsonNEP kB T_L R_L ^ 2) Tw) :
    IsWhiteFilteredVariance Vtot (m.loadPSDGamma kB T γ T_L R_L) Tw := fun h => by
  rw [hindep h, Fin.sum_univ_three, hphonon h, hjohnson h, hload h, loadPSDGamma]; ring

/-- **Error floor at the link's own `γ`, with a noisy series load.** -/
theorem load_error_floor_gamma (m : ETFModel) {kB T γ T_L R_L Tw : ℝ} {Vtot : (ℝ → ℝ) → ℝ}
    {V : Fin 3 → (ℝ → ℝ) → ℝ} {s hf : ℝ → ℝ} {μ₀ μ₁ σ t : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < m.G) (hγ : 0 < γ)
    (hindep : IsUncorrelatedAt Finset.univ Vtot V)
    (hphonon : IsThermalFluctuationLimitedGamma (V 0) m kB T γ Tw)
    (hjohnson : IsWhiteFilteredVariance (V 1) (m.johnsonNEP kB T ^ 2) Tw)
    (hload : IsWhiteFilteredVariance (V 2) (m.loadJohnsonNEP kB T_L R_L ^ 2) Tw)
    (hTw : 0 ≤ Tw) (hadm : IsAdmissibleFilter Tw s hf)
    (hs : IntervalIntegrable (fun x => s x ^ 2) volume 0 Tw)
    (hσ : 0 < σ) (hμle : μ₀ ≤ μ₁)
    (hμ : μ₁ - μ₀ = ∫ x in (0:ℝ)..Tw, hf x * s x) (hσV : σ = Real.sqrt (Vtot hf)) :
    gaussianQ (matchedBudget (m.loadPSDGamma kB T γ T_L R_L) Tw s / 2)
      ≤ avgAssignmentError (thrErr0 μ₀ σ t) (thrErr1 μ₁ σ t) :=
  error_floor_from_budget (m.isWhite_loadPSDGamma hindep hphonon hjohnson hload)
    (m.loadPSDGamma_pos T_L R_L hkB hT hG hγ) hTw hadm hs hσ hμle hμ hσV

/-- **Phonon floor at the link's own `γ`.** Any readout with white noise of density at least the
phonon density at `γ` obeys the floor computed from the phonon noise alone. -/
theorem phonon_error_floor_gamma (m : ETFModel) {kB T γ Tw S₀ : ℝ} {Vtot : (ℝ → ℝ) → ℝ}
    {s hf : ℝ → ℝ} {μ₀ μ₁ σ t : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < m.G) (hγ : 0 < γ)
    (hwhite : IsWhiteFilteredVariance Vtot S₀ Tw) (hge : m.phononPSDGamma kB T γ ≤ S₀)
    (hTw : 0 ≤ Tw) (hadm : IsAdmissibleFilter Tw s hf)
    (hs : IntervalIntegrable (fun x => s x ^ 2) volume 0 Tw)
    (hσ : 0 < σ) (hμle : μ₀ ≤ μ₁)
    (hμ : μ₁ - μ₀ = ∫ x in (0:ℝ)..Tw, hf x * s x) (hσV : σ = Real.sqrt (Vtot hf)) :
    gaussianQ (matchedBudget (m.phononPSDGamma kB T γ) Tw s / 2)
      ≤ avgAssignmentError (thrErr0 μ₀ σ t) (thrErr1 μ₁ σ t) := by
  have hph := m.phononPSDGamma_pos hkB hT hG hγ
  refine le_trans (gaussianQ_antitone ?_)
    (error_floor_from_budget hwhite (hph.trans_le hge) hTw hadm hs hσ hμle hμ hσV)
  have := matchedBudget_antitone_psd (T := Tw) hph hge s
  linarith

/-- **The floor is attained.** For every model, every link factor and load, and every template `s`
of positive energy on the window, there are channel variances, means, a noise scale and a threshold
that satisfy all hypotheses of `load_error_floor_gamma` with the matched filter `h = s`, and the
average error equals the floor. -/
theorem load_error_floor_gamma_attained (m : ETFModel) {kB T γ T_L R_L Tw : ℝ} {s : ℝ → ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hG : 0 < m.G) (hγ : 0 < γ)
    (hs : IntervalIntegrable (fun x => s x ^ 2) volume 0 Tw)
    (hE : 0 < ∫ x in (0:ℝ)..Tw, s x ^ 2) :
    ∃ (Vtot : (ℝ → ℝ) → ℝ) (V : Fin 3 → (ℝ → ℝ) → ℝ) (μ₀ μ₁ σ t : ℝ),
      IsUncorrelatedAt Finset.univ Vtot V ∧
      IsThermalFluctuationLimitedGamma (V 0) m kB T γ Tw ∧
      IsWhiteFilteredVariance (V 1) (m.johnsonNEP kB T ^ 2) Tw ∧
      IsWhiteFilteredVariance (V 2) (m.loadJohnsonNEP kB T_L R_L ^ 2) Tw ∧
      IsAdmissibleFilter Tw s s ∧ 0 < σ ∧ μ₀ ≤ μ₁ ∧
      μ₁ - μ₀ = (∫ x in (0:ℝ)..Tw, s x * s x) ∧ σ = Real.sqrt (Vtot s) ∧
      avgAssignmentError (thrErr0 μ₀ σ t) (thrErr1 μ₁ σ t) =
        gaussianQ (matchedBudget (m.loadPSDGamma kB T γ T_L R_L) Tw s / 2) := by
  set S := m.loadPSDGamma kB T γ T_L R_L with hS
  have hSpos : 0 < S := m.loadPSDGamma_pos T_L R_L hkB hT hG hγ
  set E := ∫ x in (0:ℝ)..Tw, s x ^ 2 with hEdef
  let V : Fin 3 → (ℝ → ℝ) → ℝ := fun i h =>
    (![m.phononPSDGamma kB T γ, m.johnsonNEP kB T ^ 2, m.loadJohnsonNEP kB T_L R_L ^ 2] i) / 2 *
      ∫ x in (0:ℝ)..Tw, h x ^ 2
  have hV : (fun h => ∑ i, V i h) s = S / 2 * E := by
    simp only [V, Fin.sum_univ_three, hS, loadPSDGamma, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hEdef]
    ring
  have hsq : (fun x => s x * s x) = fun x => s x ^ 2 := by funext x; rw [sq]
  refine ⟨fun h => ∑ i, V i h, V, 0, E, √(S / 2 * E), (0 + E) / 2, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, ⟨hs, by rw [hsq]; exact hs⟩, Real.sqrt_pos.2 (by positivity), hE.le,
    by rw [hsq, sub_zero], by rw [hV], ?_⟩
  obtain ⟨h0, h1⟩ := midpoint_threshold_symmetric (μ₀ := 0) (μ₁ := E) (σ := √(S / 2 * E))
  have hkey : (E - 0) / (2 * √(S / 2 * E)) = matchedBudget S Tw s / 2 := by
    unfold matchedBudget
    rw [← hEdef, sub_zero, mul_comm 2 (√_), ← div_div]
    congr 1
    rw [div_eq_iff (Real.sqrt_pos.2 (by positivity)).ne', ← Real.sqrt_mul (by positivity),
      show 2 * E / S * (S / 2 * E) = E ^ 2 by field_simp, Real.sqrt_sq hE.le]
  rw [h0, h1, hkey, avgAssignmentError]
  ring

end ETFModel

end SKEFTHawking.Electrothermal
