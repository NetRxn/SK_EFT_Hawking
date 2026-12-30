/-
# Phase 6n Wave 2b — Reservoir-coupled / Lindblad detailed-balance forms (Session 14, 2026-05-05)

Adds the **reservoir-coupling** dimension to Wave 2b's classical-Crooks
substrate. Where `IsCrooksRatio` (Setup.lean) captures the algebraic
fluctuation-theorem identity and the four Stage-1 axiomatization
predicates (Tasaki / Åberg / Kafri-Deffner / Kirkwood-Dirac) all share
that same surface form, the present module strengthens to a substantive
non-vacuity condition appropriate to *thermal-reservoir-coupled* (open-
system) measurement schemes.

**Substantive content shipped here:**

  1. `IsReservoirCoupled MS β` — strengthening of `IsCrooksRatio` requiring
     the forward distribution to be strictly positive at `W = 0` (the
     dissipation-zero point). This rules out the trivial zero scheme as
     a "physical" reservoir-coupled witness; the linear-response Gaussian
     of Wave 2b §A2 is the FIRST non-trivial witness.

  2. `IsLindbladDetailedBalance MS β` — Stage-1 form aliased to
     `IsReservoirCoupled` at this layer. Section 6 adds explicit rates
     and checks the population dynamics of a finite reset separately.

  3. `linearResponseMeasurementScheme_isReservoirCoupled` — first
     non-trivial substantive witness: the linear-response Gaussian of
     §SKEFTConnection is reservoir-coupled at every β with any non-zero σ².
     Non-vacuity at `W = 0`: `exp(-(0 - β·σ²/2)²/(2σ²)) > 0` via
     `Real.exp_pos`.

  4. `linearResponseMeasurementScheme_isLindbladDetailedBalance` —
     same scheme is Lindblad detailed-balance compatible at every β.

  5. **Wave 2a → Wave 2b cross-bridge `skeft_substrate_yields_lindbladDB_scheme`**:
     given `A : SKEFTAxioms action β`, extract `c : FirstOrderCoeffs` with
     `FirstOrderKMS c β` from `A.dynamical_KMS`; conditional on `c.i₂ ≠ 0`,
     the linear-response measurement scheme parameterized by σ² := c.i₂
     is Lindblad-detailed-balance compatible at β.

  6. `firstOrderDissipative_yields_lindbladDB_scheme` — concrete
     unconditional witness for `firstOrderDissipativeAction` with γ₂ > 0
     (so c.i₂ = γ₂/β > 0).

  7. `wave_2b_reservoir_coupled_closure` — closure summary bundling the
     reservoir-coupling, Lindblad-detailed-balance, and all four Stage-1
     axiomatization-predicate witnesses into a single MeasurementScheme.

**Substantive load-bearing finding.** The non-vacuity condition
(forward distribution non-zero at `W = 0`) is the cleanest Stage-1
discriminator between the trivial zero scheme (which satisfies
`IsCrooksRatio` vacuously at every β) and any genuine thermal-reservoir-
coupled scheme. The linear-response Gaussian of §A2 is the canonical
non-trivial witness — and its non-vacuity follows structurally from
`Real.exp_pos`, not from any specific value of σ² or β. This makes
the reservoir-coupling annotation a robust Stage-1 substrate property
that survives every parameter choice.

**Cross-bridge to existing infrastructure:**
  - The SKEFTAxioms substrate (Wave 2a Session-7+) extracts `c.i₂`
    from `A.dynamical_KMS` (algebraic-FDR form). The non-zero
    `c.i₂` condition corresponds to non-trivial thermal noise — the
    physical reservoir-coupling content. For the canonical
    `firstOrderDissipativeAction` with γ₂ > 0, c.i₂ = γ₂/β is
    automatically positive, discharging the conditional.
  - The rates in §6 carry no assertion that the measurement scheme
    arises from their dynamics.

**MCP-driven, zero Aristotle escalation, zero new sorry, zero new axioms.**

References:
- Manzano-Horowitz-Parrondo, Phys. Rev. X 8, 031037 (2018) —
  Lindblad master equation + Crooks fluctuation theorem.
- Kurchan, J. Stat. Mech. 2007 P07005 — quantum trajectory work theorem.
- Falasco-Esposito, Rev. Mod. Phys. 97, 011001 (2025) — discrete-time
  Markov-jump-process Crooks substrate (the non-Gaussian Stage 2-3
  generalization target).
- `lean/SKEFTHawking/QuantumCrooks/SKEFTConnection.lean` — Wave 2b ↔
  Wave 2a cross-bridge from §A2.
- Phase 6n Roadmap recommended-next-up #12 (reservoir-coupled forms).
-/
import SKEFTHawking.QuantumCrooks.SKEFTConnection
import SKEFTHawking.FiniteGibbsReset

namespace SKEFTHawking.QuantumCrooks

open SKEFTHawking.GloriosoLiu
open SKEFTHawking.SKDoubling

/-! ## §1. Reservoir-coupling and Lindblad detailed-balance predicates -/

/-- **A measurement scheme is "reservoir-coupled at β"** if it satisfies the
classical Crooks ratio at β AND its forward distribution is strictly
positive at `W = 0` (the dissipation-zero point).

Strengthens `IsCrooksRatio` with a substantive non-vacuity condition:
the trivial zero scheme satisfies `IsCrooksRatio` at every β
(vacuously), but is NOT reservoir-coupled at any β because its forward
distribution is zero at `W = 0`. The linear-response Gaussian of
§SKEFTConnection is the first non-trivial reservoir-coupled witness.

The non-vacuity at `W = 0` captures the physical content: a thermal-
reservoir-coupled scheme has non-zero probability density of zero
work transfer (the "dissipation-zero" event). The trivial zero scheme
has zero probability for every work value, including zero — degenerate.

The Stage-1 form is intentionally simple: just non-vacuity + Crooks
ratio. The Stage-2-3 distinguishing form will require explicit jump-
operator algebra on a density-matrix substrate. -/
def IsReservoirCoupled (MS : MeasurementScheme) (β : ℝ) : Prop :=
  IsCrooksRatio (MS.forward β) (MS.reverse β) β ∧
    0 < (MS.forward β).P 0

/-- A Stage-1 label for reservoir coupling. Neither this label nor the
independent rates in §6 identify a generator for the measurement scheme. -/
def IsLindbladDetailedBalance (MS : MeasurementScheme) (β : ℝ) : Prop :=
  IsReservoirCoupled MS β

/-- **The trivial zero scheme is NOT reservoir-coupled at any β.**

Substantive separation theorem: the trivial scheme satisfies
`IsCrooksRatio` (zero distributions trivially satisfy the ratio) but
fails the non-vacuity condition because (`MeasurementScheme.trivial`).
forward β has P(0) = 0 for any β. This is what makes
`IsReservoirCoupled` a substantive strengthening of `IsCrooksRatio`. -/
theorem trivialScheme_not_isReservoirCoupled (β : ℝ) :
    ¬ IsReservoirCoupled MeasurementScheme.trivial β := by
  intro ⟨_, h_pos⟩
  -- (MeasurementScheme.trivial.forward β).P 0 = WorkDistribution.zero.P 0 = 0
  simp [MeasurementScheme.trivial, WorkDistribution.zero] at h_pos

/-! ## §2. Linear-response scheme is reservoir-coupled and Lindblad-DB compatible -/

/-- **First non-trivial substantive witness: the linear-response measurement
scheme is reservoir-coupled at every β with any non-zero σ².**

Non-vacuity at `W = 0`:
  `(forward β).P 0 = exp(-(0 - β·σ²/2)²/(2σ²)) = exp(-(β·σ²/2)²/(2σ²)) > 0`
via `Real.exp_pos` — strictly positive for any real argument.

Crooks ratio: from §SKEFTConnection's
`linearResponseMeasurementScheme_isCrooksRatio`. -/
theorem linearResponseMeasurementScheme_isReservoirCoupled
    (σ_sq : ℝ) (h_σ : σ_sq ≠ 0) (β : ℝ) :
    IsReservoirCoupled (linearResponseMeasurementScheme σ_sq) β := by
  refine ⟨linearResponseMeasurementScheme_isCrooksRatio σ_sq h_σ β, ?_⟩
  -- Forward distribution at W = 0 is positive
  show 0 < linearResponseGaussian (β * σ_sq / 2) σ_sq 0
  unfold linearResponseGaussian
  exact Real.exp_pos _

/-- **The linear-response scheme is Lindblad detailed-balance compatible at
every β.** Same content as reservoir-coupling at Stage 1 (the predicates
are aliased); the annotation is meaningful for downstream cross-bridges. -/
theorem linearResponseMeasurementScheme_isLindbladDetailedBalance
    (σ_sq : ℝ) (h_σ : σ_sq ≠ 0) (β : ℝ) :
    IsLindbladDetailedBalance (linearResponseMeasurementScheme σ_sq) β :=
  linearResponseMeasurementScheme_isReservoirCoupled σ_sq h_σ β

/-! ## §3. Wave 2a → Wave 2b cross-bridge (reservoir-coupled form) -/

/-- **Substantive substrate-level bridge: under SKEFTAxioms at β > 0, the
dynamical-KMS algebraic-FDR witness extracts `c : FirstOrderCoeffs` whose
noise coefficient `c.i₂` parameterizes a Lindblad-detailed-balance-
compatible measurement scheme (conditional on `c.i₂ ≠ 0`).**

Mirrors §SKEFTConnection's `skeft_substrate_yields_TPM_scheme` with the
reservoir-coupling annotation. The Lindblad-DB compatibility is the
substantive content: the linear-response scheme arising from the SKEFT
substrate is reservoir-coupled in the technical sense (non-vacuous +
Crooks ratio), which Stage-2-3 will lift to explicit Lindblad jump-
operator content.

The conditional `c.i₂ ≠ 0` form is the standard non-vacuity hypothesis
inherited from Wave 2c Stage 4 (`skeft_substrate_yields_WFormGC`); for
non-degenerate dissipative substrates (γ₂ > 0 in
`firstOrderDissipativeAction`), the condition is automatic. -/
theorem skeft_substrate_yields_lindbladDB_scheme
    (action : SKAction) (β : ℝ) (_hβ : 0 < β) (A : SKEFTAxioms action β) :
    ∃ c : FirstOrderCoeffs,
      (∀ f : SKFields, action.lagrangian f = (firstOrderAction c).lagrangian f) ∧
      FirstOrderKMS c β ∧
      (c.i2 ≠ 0 →
        IsLindbladDetailedBalance (linearResponseMeasurementScheme c.i2) β) := by
  obtain ⟨c, hL, hKMS⟩ := A.dynamical_KMS
  refine ⟨c, hL, hKMS, fun hi2 => ?_⟩
  exact linearResponseMeasurementScheme_isLindbladDetailedBalance c.i2 hi2 β

/-! ## §4. Concrete substantive witness for `firstOrderDissipativeAction` -/

/-- **Concrete substantive witness: `firstOrderDissipativeAction` with
γ₂ > 0 yields the full Wave 2a → Wave 2b reservoir-coupled cross-bridge
unconditionally.**

For `firstOrderDissipativeAction(coeffs, β)` with `coeffs.gamma_2 > 0`
and `β > 0`, the explicit FirstOrderCoeffs witness has
`c.i₂ = γ₂/β > 0` (extracted via §SKEFTConnection.firstOrderDissipative_yields_TPM_scheme),
discharging the conditional in §3. The linear-response measurement
scheme parameterized by σ² := γ₂/β is Lindblad-detailed-balance
compatible at β unconditionally.

Parallels Wave 2c Session-8 `firstOrderDissipative_yields_WFormGC`
at the reservoir-coupled level. -/
theorem firstOrderDissipative_yields_lindbladDB_scheme
    (coeffs : DissipativeCoeffs) (β : ℝ) (hβ : 0 < β)
    (h_gamma2 : 0 < coeffs.gamma_2) :
    ∃ c : FirstOrderCoeffs,
      (∀ f : SKFields,
        (firstOrderDissipativeAction coeffs β).lagrangian f
          = (firstOrderAction c).lagrangian f) ∧
      FirstOrderKMS c β ∧
      0 < c.i2 ∧
      IsReservoirCoupled (linearResponseMeasurementScheme c.i2) β ∧
      IsLindbladDetailedBalance (linearResponseMeasurementScheme c.i2) β := by
  obtain ⟨c, hL, hKMS, h_pos, _, _, _, _⟩ :=
    firstOrderDissipative_yields_TPM_scheme coeffs β hβ h_gamma2
  refine ⟨c, hL, hKMS, h_pos, ?_, ?_⟩
  · exact linearResponseMeasurementScheme_isReservoirCoupled c.i2 h_pos.ne' β
  · exact linearResponseMeasurementScheme_isLindbladDetailedBalance c.i2 h_pos.ne' β

/-! ## §5. Closure summary -/

/-- **Wave 2b reservoir-coupled-forms closure.**

The canonical first-order dissipative SK-EFT action with γ₂ > 0 and β > 0
yields a single MeasurementScheme MS = `linearResponseMeasurementScheme c.i₂`
that satisfies, simultaneously:

  1. All four Stage-1 axiomatization predicates: Tasaki, Åberg,
     Kafri-Deffner, Kirkwood-Dirac (from §SKEFTConnection).
  2. `IsReservoirCoupled MS β` — substantive non-vacuity strengthening.
  3. `IsLindbladDetailedBalance MS β` — thermal-reservoir-coupled
     annotation.
  4. The FDR-extracted `c : FirstOrderCoeffs` with `FirstOrderKMS c β`
     and `0 < c.i₂` (positive thermal noise from positive dissipation).

This is the Wave 2b parallel of Wave 2c's
`firstOrderDissipative_yields_horizon_crooks_with_GC`: the same
SK-EFT substrate produces a measurement scheme satisfying the full
suite of Stage-1 quantum-Crooks-axiomatization content plus the
reservoir-coupling annotation.

The closure preserves the Verlinde-vs-Jacobson distinction: the
reservoir-coupling content is at the Jacobson-equilibrium-Clausius-on-
Rindler-horizon level (thermal bath at inverse temperature β), not the
Verlinde-gravity-as-entropic-force level (which would require
identifying gravity itself as the reservoir). -/
theorem wave_2b_reservoir_coupled_closure
    (coeffs : DissipativeCoeffs) (β : ℝ) (hβ : 0 < β)
    (h_gamma2 : 0 < coeffs.gamma_2) :
    ∃ c : FirstOrderCoeffs, ∃ MS : MeasurementScheme,
      (∀ f : SKFields,
        (firstOrderDissipativeAction coeffs β).lagrangian f
          = (firstOrderAction c).lagrangian f) ∧
      FirstOrderKMS c β ∧
      0 < c.i2 ∧
      MS = linearResponseMeasurementScheme c.i2 ∧
      IsTasakiTPMScheme MS ∧
      IsAbergCoherentScheme MS ∧
      IsKafriDeffnerUnitalScheme MS ∧
      IsKirkwoodDiracScheme MS ∧
      IsReservoirCoupled MS β ∧
      IsLindbladDetailedBalance MS β := by
  obtain ⟨c, hL, hKMS, h_pos, hT, hA, hK, hQ⟩ :=
    firstOrderDissipative_yields_TPM_scheme coeffs β hβ h_gamma2
  refine ⟨c, linearResponseMeasurementScheme c.i2,
          hL, hKMS, h_pos, rfl, hT, hA, hK, hQ, ?_, ?_⟩
  · exact linearResponseMeasurementScheme_isReservoirCoupled c.i2 h_pos.ne' β
  · exact linearResponseMeasurementScheme_isLindbladDetailedBalance c.i2 h_pos.ne' β

/-! ## §6. Positive two-level jump rates

For the gap ω = E_excited − E_ground, detailed balance reads
`k_↑ = k_↓ · exp(-β·ω)`. The stationary populations are proportional to
`(k_↓, k_↑)` in ground, excited order. We check the sign against both
their ratio and the excited population of a two-level Gibbs reset.

The witness adds data to §1. It does not require the selected jumps to
generate the measurement scheme.

References:
- Manzano-Horowitz-Parrondo, Phys. Rev. X 8, 031037 (2018), §III —
  Lindblad detailed-balance jump-operator algebra.
- Falasco-Esposito, Rev. Mod. Phys. 97, 011001 (2025), §IV —
  Markovian jump-process Crooks substrate.
- `temporary/working-docs/phase6n/6n_gamma_kms_framework_finding.md`
  — KMS framework establishing the algebraic-FDR form. -/

/-- Positive raising and lowering rates with the signed excitation gap. -/
structure ThermalJumpPair where
  /-- Raising rate `k_↑` (transition from ground state to excited). -/
  rate_up : ℝ
  /-- Lowering rate `k_↓` (transition from excited state to ground). -/
  rate_down : ℝ
  /-- Energy gap `ω = E_excited - E_ground`. -/
  ω : ℝ
  /-- `k_↑ > 0` (positive raising rate). -/
  rate_up_pos : 0 < rate_up
  /-- `k_↓ > 0` (positive lowering rate). -/
  rate_down_pos : 0 < rate_down

/-- Boltzmann balance at finite inverse temperature β.
The stationary ratio p_excited / p_ground is exp(−β·ω). -/
def ThermalJumpPair.satisfiesDetailedBalance
    (J : ThermalJumpPair) (β : ℝ) : Prop :=
  J.rate_up = J.rate_down * Real.exp (-β * J.ω)

/-- Construct the pair from the positive lowering rate. The third argument
formerly specified the raising rate. To prescribe raising rate u, pass
u · exp(β·ω) as the lowering rate. -/
noncomputable def ThermalJumpPair.thermal
    (β ω rate_down : ℝ) (h : 0 < rate_down) : ThermalJumpPair where
  rate_up := rate_down * Real.exp (-β * ω)
  rate_down := rate_down
  ω := ω
  rate_up_pos := mul_pos h (Real.exp_pos _)
  rate_down_pos := h

/-- The canonical thermal jump pair satisfies detailed balance by
construction. -/
theorem ThermalJumpPair.thermal_satisfiesDetailedBalance
    (β ω rate_down : ℝ) (h : 0 < rate_down) :
    (ThermalJumpPair.thermal β ω rate_down h).satisfiesDetailedBalance β := rfl

/-- The normalized stationary populations balance the two opposite fluxes. -/
theorem ThermalJumpPair.stationary_populations_balance (J : ThermalJumpPair) :
    (J.rate_down / (J.rate_down + J.rate_up)) * J.rate_up =
      (J.rate_up / (J.rate_down + J.rate_up)) * J.rate_down := by
  ring

/-- The Boltzmann ratio is the ratio of the normalized stationary populations. -/
theorem ThermalJumpPair.satisfiesDetailedBalance_iff_stationary_ratio
    (J : ThermalJumpPair) (β : ℝ) :
    J.satisfiesDetailedBalance β ↔
      (J.rate_up / (J.rate_down + J.rate_up)) /
        (J.rate_down / (J.rate_down + J.rate_up)) = Real.exp (-β * J.ω) := by
  have hs : J.rate_down + J.rate_up ≠ 0 :=
    (add_pos J.rate_down_pos J.rate_up_pos).ne'
  have hr : (J.rate_up / (J.rate_down + J.rate_up)) /
      (J.rate_down / (J.rate_down + J.rate_up)) = J.rate_up / J.rate_down := by
    exact div_div_div_cancel_right₀ hs _ _
  rw [hr, div_eq_iff J.rate_down_pos.ne', ThermalJumpPair.satisfiesDetailedBalance]
  rw [mul_comm (Real.exp (-β * J.ω)) J.rate_down]

/-- Ordered ground/excited energy labels for the two-level reset. -/
def ThermalJumpPair.twoLevelEnergy (ω : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then 0 else ω

open FinitePositiveKernel.GibbsReset in
/-- Positive off-diagonal rates of the existing finite Gibbs reset generator. -/
noncomputable def ThermalJumpPair.ofGibbsReset (β ω γ : ℝ) (hγ : 0 < γ) :
    ThermalJumpPair where
  rate_up := γ * gibbsWeights (ThermalJumpPair.twoLevelEnergy ω) β 1
  rate_down := γ * gibbsWeights (ThermalJumpPair.twoLevelEnergy ω) β 0
  ω := ω
  rate_up_pos := mul_pos hγ (gibbsWeights_pos _ _ _)
  rate_down_pos := mul_pos hγ (gibbsWeights_pos _ _ _)

open FinitePositiveKernel.GibbsReset in
theorem ThermalJumpPair.ofGibbsReset_satisfiesDetailedBalance
    (β ω γ : ℝ) (hγ : 0 < γ) :
    (ThermalJumpPair.ofGibbsReset β ω γ hγ).satisfiesDetailedBalance β := by
  change γ * gibbsWeights (ThermalJumpPair.twoLevelEnergy ω) β 1 =
    (γ * gibbsWeights (ThermalJumpPair.twoLevelEnergy ω) β 0) * Real.exp (-β * ω)
  simp [gibbsWeights, ThermalJumpPair.twoLevelEnergy, mul_assoc]

/-- A positive inverse-temperature gap suppresses excitation. This fails
for the reversed sign even though the equal-rates control still passes. -/
theorem ThermalJumpPair.rate_up_lt_rate_down {J : ThermalJumpPair} {β : ℝ}
    (h : J.satisfiesDetailedBalance β) (hgap : 0 < β * J.ω) :
    J.rate_up < J.rate_down := by
  have he : Real.exp (-β * J.ω) < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr hgap)
  rw [show J.rate_up = J.rate_down * Real.exp (-β * J.ω) from h]
  exact mul_lt_of_lt_one_right J.rate_down_pos he

open FinitePositiveKernel.GibbsReset FinitePositiveKernel.DiagonalLindblad OpenSystems in
/-- The excited population of the actual two-level reset evolves by these rates.
The reset includes diagonal jumps. This statement concerns one diagonal
entry and does not identify the full generator with a two-jump model. -/
theorem ThermalJumpPair.ofGibbsReset_excited_derivative
    (β ω γ : ℝ) (hγ : 0 < γ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (lindbladGenerator 0 (jumps (gibbsWeights (ThermalJumpPair.twoLevelEnergy ω) β) γ)
      X) 1 1 =
    X 0 0 * ((ThermalJumpPair.ofGibbsReset β ω γ hγ).rate_up : ℂ) -
      X 1 1 * ((ThermalJumpPair.ofGibbsReset β ω γ hγ).rate_down : ℂ) := by
  let w := gibbsWeights (ThermalJumpPair.twoLevelEnergy ω) β
  have hn : ∑ i, w i = 1 := gibbsWeights_normalized _ _
  have hsum : (w 0 : ℂ) + (w 1 : ℂ) = 1 := by
    rw [Fin.sum_univ_two] at hn
    exact_mod_cast hn
  rw [generator_state w (fun i => (gibbsWeights_pos _ _ i).le) hn γ hγ.le]
  change ((γ : ℂ) • (X.trace • density w - X)) 1 1 =
    X 0 0 * ((γ * w 1 : ℝ) : ℂ) - X 1 1 * ((γ * w 0 : ℝ) : ℂ)
  simp [Matrix.trace, Fin.sum_univ_two, density]
  linear_combination (γ : ℂ) * X 1 1 * hsum

/-- **Substantive separation: equal rates fail detailed balance at
nonzero β·ω.**

Concrete witness that `satisfiesDetailedBalance` is non-trivial: a jump
pair with `k_↑ = k_↓ = k` (no asymmetry) does NOT satisfy detailed
balance unless `β·ω = 0`. This rules out the "trivial" symmetric pair
as a thermal-DB witness. -/
theorem ThermalJumpPair.equal_rates_fail_detailedBalance
    (k ω β : ℝ) (hk : 0 < k) (hβω : β * ω ≠ 0) :
    ¬ ({rate_up := k, rate_down := k, ω := ω,
        rate_up_pos := hk, rate_down_pos := hk}
        : ThermalJumpPair).satisfiesDetailedBalance β := by
  intro h
  -- h : k = k * exp(-β·ω)
  -- ⇒ exp(-β·ω) = 1 ⇒ -β·ω = 0 ⇒ β·ω = 0, contradiction
  have h1 : Real.exp (-β * ω) = 1 := by
    have h' : k = k * Real.exp (-β * ω) := h
    have hk_ne : k ≠ 0 := hk.ne'
    have : k * 1 = k * Real.exp (-β * ω) := by rw [mul_one]; exact h'
    exact (mul_left_cancel₀ hk_ne this).symm
  have h2 : -β * ω = 0 := (Real.exp_eq_one_iff (-β * ω)).mp h1
  exact hβω (by linarith)

/-- A reservoir-coupled scheme and an explicit pair of rates at the same β.
These data do not specify a coupling between the scheme and the pair. -/
structure HasLindbladDetailedBalanceWitness
    (MS : MeasurementScheme) (β : ℝ) where
  /-- Explicit thermal jump pair providing the substrate. -/
  jumps : ThermalJumpPair
  /-- The jump pair satisfies the Boltzmann-factor detailed-balance condition. -/
  detailed_balance : jumps.satisfiesDetailedBalance β
  /-- The MS itself is reservoir-coupled at β. -/
  reservoir_coupled : IsReservoirCoupled MS β

/-- Forget the independently chosen jump rates. -/
theorem hasLindbladDetailedBalanceWitness_implies_isReservoirCoupled
    {MS : MeasurementScheme} {β : ℝ}
    (h : HasLindbladDetailedBalanceWitness MS β) :
    IsReservoirCoupled MS β := h.reservoir_coupled

/-- At any finite β, the normalized finite reset gives an independent
pair for every reservoir-coupled scheme. -/
theorem nonempty_lindbladWitness_iff_isReservoirCoupled
    (MS : MeasurementScheme) (β : ℝ) :
    Nonempty (HasLindbladDetailedBalanceWitness MS β) ↔ IsReservoirCoupled MS β := by
  constructor
  · rintro ⟨h⟩
    exact h.reservoir_coupled
  · intro h
    exact ⟨⟨ThermalJumpPair.ofGibbsReset β 1 1 one_pos,
      ThermalJumpPair.ofGibbsReset_satisfiesDetailedBalance β 1 1 one_pos, h⟩⟩

/-- Pair the linear-response scheme with rates set by the supplied lowering rate. -/
noncomputable def linearResponseMeasurementScheme_hasLindbladDetailedBalanceWitness
    (σ_sq : ℝ) (h_σ : σ_sq ≠ 0)
    (β ω rate_down : ℝ) (h_k : 0 < rate_down) :
    HasLindbladDetailedBalanceWitness
      (linearResponseMeasurementScheme σ_sq) β where
  jumps := ThermalJumpPair.thermal β ω rate_down h_k
  detailed_balance :=
    ThermalJumpPair.thermal_satisfiesDetailedBalance β ω rate_down h_k
  reservoir_coupled :=
    linearResponseMeasurementScheme_isReservoirCoupled σ_sq h_σ β

/-- Symmetric (equal-rates) jump pair as a named `ThermalJumpPair` value.
Used in the closure summary as a concrete substantive non-DB witness. -/
def ThermalJumpPair.symmetric (k ω : ℝ) (hk : 0 < k) : ThermalJumpPair where
  rate_up := k
  rate_down := k
  ω := ω
  rate_up_pos := hk
  rate_down_pos := hk

/-- The thermal pair with the given lowering rate satisfies balance.
At nonzero β·ω the symmetric pair fails. The final component packages
the thermal pair alongside the linear-response scheme. -/
noncomputable def stage2_3_thermal_jump_pair_closure
    (σ_sq : ℝ) (h_σ : σ_sq ≠ 0)
    (β ω rate_down : ℝ) (h_k : 0 < rate_down) (hβω : β * ω ≠ 0) :
    PProd
      ((ThermalJumpPair.thermal β ω rate_down h_k).satisfiesDetailedBalance β)
      (PProd
        (¬ (ThermalJumpPair.symmetric rate_down ω h_k).satisfiesDetailedBalance β)
        (HasLindbladDetailedBalanceWitness
          (linearResponseMeasurementScheme σ_sq) β)) :=
  ⟨ThermalJumpPair.thermal_satisfiesDetailedBalance β ω rate_down h_k,
   ThermalJumpPair.equal_rates_fail_detailedBalance rate_down ω β h_k hβω,
   linearResponseMeasurementScheme_hasLindbladDetailedBalanceWitness
     σ_sq h_σ β ω rate_down h_k⟩

end SKEFTHawking.QuantumCrooks
